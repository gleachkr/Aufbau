import assert from "node:assert/strict";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import { spawnSync } from "node:child_process";

const packageRoot = resolve(process.argv[2] ?? "zig-out/npm/@aufbau");
const fixtureRoot = resolve("tests/proof_cases");
const tempRoot = await mkdtemp(join(tmpdir(), "aufbau-node-wasm-"));

try {
  await writeFile(
    join(tempRoot, "package.json"),
    JSON.stringify({ private: true, type: "module" }),
  );

  const tarballs = [];
  for (const packageName of ["compiler", "verifier", "lsp"]) {
    const output = run("npm", [
      "pack",
      join(packageRoot, packageName),
      "--json",
      "--pack-destination",
      tempRoot,
    ]);
    const packed = JSON.parse(output);
    assert.equal(packed.length, 1);
    tarballs.push(join(tempRoot, packed[0].filename));
  }

  run(
    "npm",
    [
      "install",
      "--ignore-scripts",
      "--no-audit",
      "--no-fund",
      "--package-lock=false",
      ...tarballs,
    ],
    { cwd: tempRoot },
  );

  const runner = join(tempRoot, "smoke.mjs");
  await writeFile(runner, smokeTestSource());
  run(process.execPath, [runner, fixtureRoot], {
    cwd: tempRoot,
    stdio: "inherit",
  });
} finally {
  await rm(tempRoot, { force: true, recursive: true });
}

function run(command, args, options = {}) {
  const result = spawnSync(command, args, {
    encoding: "utf8",
    ...options,
  });

  if (result.error) throw result.error;
  if (result.status !== 0) {
    const detail = [result.stdout, result.stderr].filter(Boolean).join("\n");
    throw new Error(
      `${basename(command)} exited with status ${result.status}\n${detail}`,
    );
  }
  return result.stdout;
}

function smokeTestSource() {
  return String.raw`
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { loadCompiler } from "@aufbau/compiler";
import { loadLspServer } from "@aufbau/lsp";
import { loadVerifier } from "@aufbau/verifier";

const fixtureRoot = process.argv[2];
const mm0Text = await readFile(join(fixtureRoot, "pass_label.mm0"), "utf8");
const proofText = await readFile(join(fixtureRoot, "pass_label.auf"), "utf8");

// A package ships its function names, for stack traces, and no debug info.
for (const name of ["compiler", "lsp", "verifier"]) {
  const file = join("node_modules/@aufbau", name, name + ".wasm");
  const module = await WebAssembly.compile(await readFile(file));
  assert.equal(WebAssembly.Module.customSections(module, "name").length, 1, name);
  assert.equal(WebAssembly.Module.customSections(module, ".debug_info").length, 0, name);
}

const compiler = await loadCompiler();
const compiled = compiler.compile(mm0Text, proofText);
assert.equal(compiled.ok, true, JSON.stringify(compiled.meta));
assert.ok(compiled.mmbBytes.length > 0, "compiler returned an empty MMB");

const verifier = await loadVerifier();
const verified = verifier.verifyPair(mm0Text, compiled.mmbBytes);
assert.equal(verified.ok, true, JSON.stringify(verified.meta));

// The file-table entry: a chain of cells the way the editor assembles them,
// with the diagnostics of a broken cell named by file and file-local offset.
const files = [
  {
    path: "/doc/prelude.mm0",
    text: "provable sort wff;\nterm top: wff;\naxiom top_i: $ top $;\n",
  },
  { path: "/doc/c1.mm0", text: 'import "prelude.mm0";\n' },
  { path: "/doc/c1.auf", text: "lemma helper: $ top $\n----\nl1: $ top $ by top_i []\n" },
  { path: "/doc/c2.mm0", text: 'import "c1.mm0";\ntheorem main: $ top $;\n' },
  { path: "/doc/c2.auf", text: "main\n----\nl1: $ top $ by helper []\n" },
];
const chained = compiler.compileFiles({ files, root: "/doc/c2.mm0" });
assert.equal(chained.ok, true, JSON.stringify(chained.meta));
// The joined theory the MMB was built from is what the verifier checks it
// against.
const joinedCheck = verifier.verifyPair(chained.joinedMm0, chained.mmbBytes);
assert.equal(joinedCheck.ok, true, JSON.stringify(joinedCheck.meta));
assert.deepEqual(
  chained.statements.map((s) => s.name).slice(-2),
  ["helper", "main"],
);
// A tactic of the theory's own, from the script beside it.
const script = { path: "/doc/prelude.lua", text: 'tactic("easy", function() return rule.top_i() end)\n' };
files[4].text = "main\n----\nl1: $ top $ by easy!\n";
const scripted = compiler.compileFiles({ files: [...files, script], root: "/doc/c2.mm0" });
assert.equal(scripted.ok, true, JSON.stringify(scripted.meta));
script.text = 'tactic("easy", function()\n  error("no luck")\nend)\n';
const unlucky = compiler.compileFiles({ files: [...files, script], root: "/doc/c2.mm0" });
assert.equal(unlucky.diagnostics[0].detail.reason, "/doc/prelude.lua:2: no luck");
script.text = "\n  x = = 1\n";
const unreadable = compiler.compileFiles({ files: [...files, script], root: "/doc/c2.mm0" });
assert.equal(unreadable.ok, false);
assert.equal(unreadable.diagnostics[0].source, "script");
assert.equal(unreadable.diagnostics[0].file, "/doc/prelude.lua");
assert.equal(
  script.text.slice(unreadable.diagnostics[0].spanStart, unreadable.diagnostics[0].spanEnd),
  "x = = 1",
);
files[4].text = "main\n----\nl1: $ top $ by nothing []\n";
const broken = compiler.compileFiles({ files, root: "/doc/c2.mm0" });
assert.equal(broken.ok, false);
const [diag] = broken.diagnostics;
assert.equal(diag.file, "/doc/c2.auf");
assert.equal(files[4].text.slice(diag.spanStart, diag.spanEnd), "nothing");
files[3].text = 'import "missing.mm0";\n';
const unresolved = compiler.compileFiles({ files, root: "/doc/c2.mm0" });
assert.equal(unresolved.ok, false);
assert.equal(unresolved.diagnostics[0].file, "/doc/c2.mm0");
assert.match(unresolved.diagnostics[0].message, /unable to import 'missing.mm0'/);

// Named unknowns come back with their values, on success and on failure.
const namedTheory = [
  "delimiter $ ( ) $;",
  "--| @unknown ?",
  "provable sort wff;",
  "term imp (a b: wff): wff; infixr imp: $->$ prec 25;",
  "axiom id (a: wff): $ a -> a $;",
  "axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;",
  "theorem t (p: wff): $ p $ > $ p $;",
  "",
].join("\n");
const namedProof = "t\n---\nl1: $ ?c -> ?c $ by id []\nl2: $ p $ by mp [l1, #1]\n";
const cValue = [{ theorem: "t", name: "?c", value: "p", partial: false }];
const named = compiler.compile(namedTheory, namedProof);
assert.equal(named.ok, true, JSON.stringify(named.meta));
assert.deepEqual(named.unknowns, cValue);
const namedOpen = compiler.compile(
  namedTheory,
  namedProof.replace("l1:", "l0: $ ?e $ by ?\nl1:"),
);
assert.equal(namedOpen.ok, false);
assert.deepEqual(namedOpen.unknowns, cValue);
// A note carries its kind and its data beside the rendered message: the
// only line must prove p, which ?e -> ?e cannot be.
const clashing = compiler.compile(namedTheory, "t\n---\nl1: $ ?e -> ?e $ by id []\n");
const clashNote = clashing.diagnostics
  .flatMap((d) => d.notes)
  .find((n) => n.kind === "names_clash_terms");
assert.ok(clashNote, JSON.stringify(clashing.diagnostics));
assert.deepEqual(
  { names: clashNote.names, line: clashNote.line, lhs: clashNote.lhs, rhs: clashNote.rhs },
  { names: ["?e"], line: "l1", lhs: "?e -> ?e", rhs: "p" },
);
assert.match(clashNote.message, /\?e -> \?e cannot equal p/);

// What nests too deeply for the stack is an error: overflowing it would kill
// the module. Tactics that try tactics fit, as do the deepest proofs of theirs.
const numeral = (n) => "(s ".repeat(n) + "z" + ")".repeat(n);
const deep = (n, by) => compiler.compileFiles({
  files: [
    {
      path: "/deep.mm0",
      text: [
        "delimiter $ ( ) $;",
        "provable sort wff; sort nat;",
        "term z: nat; term s (n: nat): nat; term Q (n: nat): wff;",
        "axiom q_z: $ Q z $;",
        "axiom q_s (n: nat): $ Q n $ > $ Q (s n) $;",
        "theorem t: $ Q " + numeral(n) + " $;",
      ].join("\n"),
    },
    {
      path: "/deep.lua",
      text: [
        'tactic("nest", function(goal)',
        "  local n = goal[1]",
        "  if not n[1] then return rule.q_z() end",
        "  return rule.q_s { try(term.Q(n[1]), call.nest {}) }",
        "end)",
        "local function prove(n) return n[1] and rule.q_s { prove(n[1]) } or rule.q_z() end",
        'tactic("inline", function(goal) return prove(goal[1]) end)',
      ].join("\n"),
    },
    {
      path: "/deep.auf",
      text: "t\n---\nl1: $ Q " + numeral(n) + " $ by " + by + "\n",
    },
  ],
  root: "/deep.mm0",
});
for (const [n, by] of [[60, "nest!"], [190, "inline!"]]) {
  const fits = deep(n, by);
  assert.equal(fits.ok, true, JSON.stringify(fits.meta));
}
const tooDeep = deep(400, "q_s [".repeat(400) + "q_z []" + "]".repeat(400));
assert.match(tooDeep.diagnostics[0].message, /nest too deeply to check/);

const lsp = await loadLspServer();
const output = lsp.process({
  jsonrpc: "2.0",
  id: 1,
  method: "initialize",
  params: {
    capabilities: {},
    processId: null,
    rootUri: null,
  },
});
const response = output.map(JSON.parse).find((message) => message.id === 1);
assert.ok(response?.result?.capabilities, "LSP initialization failed");

lsp.process({ jsonrpc: "2.0", method: "initialized", params: {} });

// A library no document holds is read from the files the host gives the
// server, as from a disk.
lsp.setFiles([
  {
    path: "/held/lib.mm0",
    text: "provable sort wff;\nterm top: wff;\naxiom top_i: $ top $;\n",
    version: 1,
  },
  {
    path: "/held/lib.lua",
    text: 'tactic("easy", function() return rule.top_i() end)\n',
    version: 1,
  },
]);
const heldOutput = [];
for (const [uri, text] of [
  ["file:///held/main.mm0", 'import "lib.mm0";\ntheorem main: $ top $;\n'],
  ["file:///held/main.auf", "main\n----\nl1: $ top $ by easy!\n"],
]) {
  heldOutput.push(...lsp.process({
    jsonrpc: "2.0",
    method: "textDocument/didOpen",
    params: { textDocument: { uri, languageId: "aufbau", version: 1, text } },
  }));
}
const heldDiagnostics = heldOutput
  .map(JSON.parse)
  .filter((message) => message.method === "textDocument/publishDiagnostics")
  .flatMap((message) => message.params.diagnostics);
assert.deepEqual(heldDiagnostics, [], JSON.stringify(heldDiagnostics));
assert.throws(
  () => lsp.setFiles([{ path: "/held/x.mm0", text: "", version: -1 }]),
  TypeError,
);
// The search tactics are offered wherever a rule name is, and they survive the
// server's applicable-rule filter — no rule filter can vouch for a placeholder.
const ruleLine = "l1: $ p $ by auto?";
for (const [uri, languageId, text] of [
  [
    "file:///smoke.mm0",
    "mm0",
    "provable sort wff;\naxiom use (p: wff): $ p $;\ntheorem main (p: wff): $ p $ > $ p $;\n",
  ],
  ["file:///smoke.auf", "aufbau", "main\n----\n" + ruleLine + "\n"],
]) {
  lsp.process({
    jsonrpc: "2.0",
    method: "textDocument/didOpen",
    params: { textDocument: { uri, languageId, version: 1, text } },
  });
}
const completionOutput = lsp.process({
  jsonrpc: "2.0",
  id: 2,
  method: "textDocument/completion",
  params: {
    textDocument: { uri: "file:///smoke.auf" },
    position: { line: 2, character: ruleLine.length },
  },
});
const completion = completionOutput
  .map(JSON.parse)
  .find((message) => message.id === 2);
const items = Array.isArray(completion?.result)
  ? completion.result
  : (completion?.result?.items ?? []);
for (const tactic of ["auto?", "exact?", "conversion?"]) {
  assert.ok(
    items.some((item) => item.label === tactic),
    "LSP completion omitted " + tactic,
  );
}
// Completing over a placeholder replaces its trailing question mark too.
const exact = items.find((item) => item.label === "exact?");
assert.deepEqual(
  [exact.textEdit.range.start.character, exact.textEdit.range.end.character],
  [ruleLine.indexOf("auto?"), ruleLine.length],
);

// A half-typed rule name does not parse, and must still not cost the reader
// the rest of the block: the indexer recovers per line.
const brokenLines = [
  "l1: $ p $ by use []",
  "l2: $ p $ by a?",
  "l3: $ p $ by use []",
];
for (const [uri, languageId, text] of [
  [
    "file:///broken.mm0",
    "mm0",
    "provable sort wff;\naxiom use (p: wff): $ p $;\ntheorem main (p: wff): $ p $ > $ p $;\n",
  ],
  [
    "file:///broken.auf",
    "aufbau",
    "main\n----\n" + brokenLines.join("\n") + "\n",
  ],
]) {
  lsp.process({
    jsonrpc: "2.0",
    method: "textDocument/didOpen",
    params: { textDocument: { uri, languageId, version: 1, text } },
  });
}
function brokenCompletion(id, line, character) {
  const output = lsp.process({
    jsonrpc: "2.0",
    id,
    method: "textDocument/completion",
    params: {
      textDocument: { uri: "file:///broken.auf" },
      position: { line, character },
    },
  });
  const message = output.map(JSON.parse).find((entry) => entry.id === id);
  const result = Array.isArray(message?.result)
    ? message.result
    : (message?.result?.items ?? []);
  return result.map((item) => item.label);
}
const brokenLabels = brokenCompletion(3, 3, brokenLines[1].length);
assert.ok(
  brokenLabels.includes("auto?"),
  "completion on a half-typed line omitted auto?",
);
// The typed token holds a question mark, so it can only become a placeholder
// and the theory's rules drop out of the list.
assert.ok(
  !brokenLabels.includes("use"),
  "a placeholder token still offered rule completions",
);
// The broken line's own label survives for the lines that follow it.
const refLabels = brokenCompletion(4, 4, "l3: $ p $ by use [".length);
for (const label of ["l1", "l2"]) {
  assert.ok(
    refLabels.includes(label),
    "reference completion after a half-typed line omitted " + label,
  );
}

// Named hypothesis refs: offered in reference slots and validated on hover.
const namedLines = ["l1: $ p $ by use [#hp]", "l2: $ p $ by use []"];
for (const [uri, languageId, text] of [
  [
    "file:///named.mm0",
    "mm0",
    "provable sort wff;\naxiom use (p: wff): $ p $;\n" +
      "theorem main (p: wff) (hp: $ p $): $ p $;\n",
  ],
  ["file:///named.auf", "aufbau", "main\n----\n" + namedLines.join("\n") + "\n"],
]) {
  lsp.process({
    jsonrpc: "2.0",
    method: "textDocument/didOpen",
    params: { textDocument: { uri, languageId, version: 1, text } },
  });
}
const namedOutput = lsp.process({
  jsonrpc: "2.0",
  id: 5,
  method: "textDocument/completion",
  params: {
    textDocument: { uri: "file:///named.auf" },
    position: { line: 3, character: "l2: $ p $ by use [".length },
  },
});
const namedMessage = namedOutput.map(JSON.parse).find((m) => m.id === 5);
const namedItems = Array.isArray(namedMessage?.result)
  ? namedMessage.result
  : (namedMessage?.result?.items ?? []);
const namedLabels = namedItems.map((item) => item.label);
for (const label of ["#1", "#hp"]) {
  assert.ok(
    namedLabels.includes(label),
    "reference completion omitted " + label,
  );
}
const hoverOutput = lsp.process({
  jsonrpc: "2.0",
  id: 6,
  method: "textDocument/hover",
  params: {
    textDocument: { uri: "file:///named.auf" },
    position: { line: 2, character: namedLines[0].indexOf("#hp") + 1 },
  },
});
const hoverMessage = hoverOutput.map(JSON.parse).find((m) => m.id === 6);
const hoverText = JSON.stringify(hoverMessage?.result ?? null);
assert.ok(
  hoverText.includes("Hypothesis ") && hoverText.includes("#1") &&
    hoverText.includes("$ p $"),
  "named hypothesis hover did not resolve: " + hoverText,
);
// A request with bad params gets an error reply, and the server keeps
// answering after it.
const badOutput = lsp.process({
  jsonrpc: "2.0",
  id: 7,
  method: "textDocument/hover",
  params: {},
});
assert.ok(
  badOutput.map(JSON.parse).some((m) => m.error),
  "a request with bad params got no error reply: " + JSON.stringify(badOutput),
);
const afterOutput = lsp.process({
  jsonrpc: "2.0",
  id: 8,
  method: "textDocument/hover",
  params: {
    textDocument: { uri: "file:///named.auf" },
    position: { line: 2, character: namedLines[0].indexOf("#hp") + 1 },
  },
});
const afterMessage = afterOutput.map(JSON.parse).find((m) => m.id === 8);
assert.ok(
  afterMessage?.result,
  "the server stopped answering after a bad request: " +
    JSON.stringify(afterOutput),
);

// A chain of rules about as deep as the checker can check is found. What
// nests deeper, by the checker's limit or by the search's own nesting guard
// (512), is a miss, rather than a trap that kills the instance. Node has twice
// the call stack of a Chromium worker, which trapped at 512 where Node did not.
function searchChain(length, id) {
  const theory = ["delimiter $ ( ) $;", "provable sort wff;", "term F: wff;"];
  for (let i = 0; i < length; i++) theory.push("term c" + i + ": wff;");
  for (let i = 0; i < length - 1; i++) {
    theory.push("axiom s" + i + ": $ c" + (i + 1) + " $ > $ c" + i + " $;");
  }
  theory.push("axiom last: $ F $ > $ c" + (length - 1) + " $;");
  theory.push("theorem deep: $ F $ > $ c0 $;");
  const name = "deep" + length;
  for (const [uri, languageId, text] of [
    ["file:///" + name + ".mm0", "mm0", theory.join("\n") + "\n"],
    ["file:///" + name + ".auf", "aufbau", "deep\n----\nl1: $ c0 $ by auto?\n"],
  ]) {
    lsp.process({
      jsonrpc: "2.0",
      method: "textDocument/didOpen",
      params: { textDocument: { uri, languageId, version: 1, text } },
    });
  }
  const output = lsp.process({
    jsonrpc: "2.0",
    id,
    method: "textDocument/codeAction",
    params: {
      textDocument: { uri: "file:///" + name + ".auf" },
      range: {
        start: { line: 2, character: 11 },
        end: { line: 2, character: 16 },
      },
      context: { diagnostics: [] },
    },
  }).map(JSON.parse);
  assert.ok(
    output.some((m) => m.id === id && !m.error),
    "a search of a chain of " + length + " got no reply: " + JSON.stringify(output).slice(0, 2000),
  );
  return output.flatMap((m) => m.params?.diagnostics ?? []).map((d) => d.message);
}
const admitted = searchChain(200, 9);
assert.ok(
  admitted.some((message) => message.startsWith("auto? search succeeded")),
  "a chain the checker can check was not found: " + JSON.stringify(admitted).slice(0, 2000),
);
for (const [length, id] of [[512, 10], [513, 11]]) {
  const refused = searchChain(length, id);
  assert.ok(
    refused.some((message) => message.includes("stopped by the nesting guard")),
    "a chain of " + length + " was not stopped for its nesting: " + JSON.stringify(refused).slice(0, 2000),
  );
}

console.log("Packed npm WASM packages load and run under Node.");
`;
}
