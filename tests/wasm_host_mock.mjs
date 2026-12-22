// The packages' wasm hosting, exercised against mock instances.
//
// A real instance cannot be made to fail an allocation, trap, or hand back
// malformed JSON on cue, so the host glue's failure paths (the buffers it
// frees when a call goes wrong, the memory view it re-reads after growth) are
// pinned here with a scripted `exports` object instead. Runs against the built
// packages: `node tests/wasm_host_mock.mjs zig-out/npm/@aufbau`.
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
import { join, resolve } from "node:path";

const packageRoot = resolve(process.argv[2] ?? "zig-out/npm/@aufbau");
const load = (name) => import(pathToFileURL(join(packageRoot, name, "index.js")));
const { loadCompiler } = await load("compiler");
const { loadVerifier } = await load("verifier");
const { LspServer, WorkerLspServer } = await load("lsp");

const encoder = new TextEncoder();

// A scripted instance. Every allocation is tracked so a test can assert that
// nothing stays live after a call, however that call ended. `call` runs in
// place of the package's entry export and may throw (a trap), grow the
// memory, or leave a result; results are written into memory only by
// `call`, so a reader that cached the old buffer would miss them.
function mockInstance(entryName, { failAllocAt = 0, call, imports } = {}) {
  let memory = { buffer: new ArrayBuffer(1 << 12) };
  const live = new Map();
  let next = 16;
  let allocs = 0;
  let result = { json: "", mmb: new Uint8Array() };
  const regions = {};

  const store = (bytes) => {
    if (bytes.length === 0) return { ptr: 0, len: 0 };
    if (next + bytes.length > memory.buffer.byteLength) {
      const grown = new ArrayBuffer(memory.buffer.byteLength * 2);
      new Uint8Array(grown).set(new Uint8Array(memory.buffer));
      memory.buffer = grown;
    }
    const ptr = next;
    new Uint8Array(memory.buffer, ptr, bytes.length).set(bytes);
    next += bytes.length;
    return { ptr, len: bytes.length };
  };

  const exports = {
    memory,
    alloc(len) {
      allocs += 1;
      if (allocs === failAllocAt) return 0;
      const ptr = next;
      next += Math.max(len, 1);
      live.set(ptr, len);
      return ptr;
    },
    free(ptr, len) {
      assert.ok(live.has(ptr), `free of a pointer never allocated: ${ptr}`);
      assert.equal(live.get(ptr), len, `free with the wrong length at ${ptr}`);
      live.delete(ptr);
    },
    result_json_ptr: () => regions.json?.ptr ?? 0,
    result_json_len: () => regions.json?.len ?? 0,
    result_mmb_ptr: () => regions.mmb?.ptr ?? 0,
    result_mmb_len: () => regions.mmb?.len ?? 0,
    set_locale(ptr, len) {
      regions.locale = { ptr, len };
    },
    [entryName](...args) {
      // Inputs must be readable at call time, from the live memory.
      const inputs = [];
      for (let i = 0; i + 1 < args.length; i += 2) {
        inputs.push(
          new Uint8Array(memory.buffer, args[i], args[i + 1]).slice(),
        );
      }
      const outcome = call ? call(inputs) : {};
      // What the LSP server writes reaches the host during the call.
      for (const text of outcome.writes ?? []) {
        const region = store(encoder.encode(text));
        imports.env.lsp_write(region.ptr, region.len);
      }
      result = { ...result, ...outcome };
      regions.json = store(encoder.encode(result.json));
      regions.mmb = store(result.mmb);
      return outcome.ok ?? 1;
    },
  };

  return {
    instance: { exports },
    liveCount: () => live.size,
    memoryBytes: () => memory.buffer.byteLength,
    inputsSeen: (bytes) => new TextDecoder().decode(bytes),
  };
}

const trap = () => {
  throw new WebAssembly.RuntimeError("unreachable executed");
};

// --- compiler --------------------------------------------------------------

{
  // Second allocation fails: the first input must be freed again.
  const mock = mockInstance("compile_sources", { failAllocAt: 2 });
  const compiler = await loadCompiler({ instance: mock.instance });
  assert.throws(() => compiler.compile("mm0", "proof"), {
    message: "WebAssembly allocation failed",
  });
  assert.equal(mock.liveCount(), 0, "first input leaked after alloc failure");
}

{
  // First allocation fails: nothing acquired, nothing freed twice.
  const mock = mockInstance("compile_sources", { failAllocAt: 1 });
  const compiler = await loadCompiler({ instance: mock.instance });
  assert.throws(() => compiler.compile("mm0", "proof"));
  assert.equal(mock.liveCount(), 0);
}

{
  // A trap inside the call propagates and both inputs are freed.
  const mock = mockInstance("compile_sources", { call: trap });
  const compiler = await loadCompiler({ instance: mock.instance });
  assert.throws(() => compiler.compile("mm0", "proof"), WebAssembly.RuntimeError);
  assert.equal(mock.liveCount(), 0, "inputs leaked after a trap");
}

{
  // Malformed result JSON: the parse error propagates, inputs are freed.
  const mock = mockInstance("compile_sources", {
    call: () => ({ json: "{not json" }),
  });
  const compiler = await loadCompiler({ instance: mock.instance });
  assert.throws(() => compiler.compile("mm0", "proof"), SyntaxError);
  assert.equal(mock.liveCount(), 0, "inputs leaked after a bad result");
}

{
  // Memory grows during the call; the result and the MMB come from the new
  // buffer, and the inputs the instance saw are the ones we sent.
  const big = "x".repeat(5000);
  let seen = null;
  const mock = mockInstance("compile_sources", {
    call: (inputs) => {
      seen = inputs.map((bytes) => mock.inputsSeen(bytes));
      return { json: `{"ok":true,"big":"${big}"}`, mmb: new Uint8Array([1, 2, 3]) };
    },
  });
  const before = mock.memoryBytes();
  const compiler = await loadCompiler({ instance: mock.instance });
  const result = compiler.compile("theory", "proof");
  assert.ok(mock.memoryBytes() > before, "the mock did not grow its memory");
  assert.deepEqual(seen, ["theory", "proof"]);
  assert.equal(result.ok, true);
  assert.equal(result.meta.big, big);
  assert.deepEqual([...result.mmbBytes], [1, 2, 3]);
  assert.equal(typeof result.durationMs, "number");
  assert.equal(mock.liveCount(), 0);
}

{
  // The instance stays usable after a failed call.
  let calls = 0;
  const mock = mockInstance("compile_sources", {
    call: () => {
      calls += 1;
      if (calls === 1) trap();
      return { json: '{"ok":false,"diagnostics":[]}' };
    },
  });
  const compiler = await loadCompiler({ instance: mock.instance });
  assert.throws(() => compiler.compile("a", "b"));
  const result = compiler.compile("a", "b");
  assert.equal(result.ok, false);
  assert.deepEqual([...result.mmbBytes], []);
  assert.equal(mock.liveCount(), 0);
}

{
  // A call that leaves no result yields a null meta rather than throwing.
  const mock = mockInstance("compile_sources");
  const compiler = await loadCompiler({ instance: mock.instance });
  const result = compiler.compile("", "");
  assert.equal(result.meta, null);
  assert.equal(mock.liveCount(), 0);
}

{
  // `locale` is delivered through the same guarded path.
  const mock = mockInstance("compile_sources");
  await loadCompiler({ instance: mock.instance, locale: "de" });
  assert.equal(mock.liveCount(), 0, "locale input leaked");
}

{
  // The file-table entry sends one JSON input and frees it on every exit.
  let seen = null;
  const mock = mockInstance("compile_files", {
    call: (inputs) => {
      seen = JSON.parse(mock.inputsSeen(inputs[0]));
      return { json: '{"ok":true}', mmb: new Uint8Array([7]) };
    },
  });
  const compiler = await loadCompiler({ instance: mock.instance });
  const result = compiler.compileFiles({
    files: [{ path: "/d/a.mm0", text: "sort s;" }],
    root: "/d/a.mm0",
  });
  assert.deepEqual(seen, {
    root: "/d/a.mm0",
    proof: null,
    files: [{ path: "/d/a.mm0", text: "sort s;" }],
  });
  assert.equal(result.ok, true);
  assert.deepEqual([...result.mmbBytes], [7]);
  assert.equal(mock.liveCount(), 0);
}

{
  const mock = mockInstance("compile_files", { call: trap });
  const compiler = await loadCompiler({ instance: mock.instance });
  assert.throws(
    () => compiler.compileFiles({ files: [], root: "/d/a.mm0" }),
    WebAssembly.RuntimeError,
  );
  assert.equal(mock.liveCount(), 0, "request leaked after a trap");
}

{
  // Past 2 GiB of memory, an i32 export reads as a negative number in JS.
  // Inputs and results living there must still be read and written. The
  // buffer is allocated lazily, so this costs no real memory.
  const high = 2 ** 31;
  const memory = { buffer: new ArrayBuffer(high + (1 << 16)) };
  const signed = (value) => value | 0;
  let next = high;
  let seen = null;
  const regions = {};
  const store = (bytes) => {
    new Uint8Array(memory.buffer, next, bytes.length).set(bytes);
    const region = { ptr: next, len: bytes.length };
    next += bytes.length;
    return region;
  };
  const freed = [];
  const exports = {
    memory,
    alloc(len) {
      const ptr = next;
      next += Math.max(len, 1);
      return signed(ptr);
    },
    free(ptr, len) {
      freed.push([ptr, len]);
    },
    compile_sources(mm0Ptr, mm0Len, proofPtr, proofLen) {
      const read = (ptr, len) =>
        new TextDecoder().decode(new Uint8Array(memory.buffer, ptr >>> 0, len));
      seen = [read(mm0Ptr, mm0Len), read(proofPtr, proofLen)];
      regions.json = store(encoder.encode('{"ok":true}'));
      regions.mmb = store(new Uint8Array([4, 5, 6]));
      return 1;
    },
    result_json_ptr: () => signed(regions.json.ptr),
    result_json_len: () => regions.json.len,
    result_mmb_ptr: () => signed(regions.mmb.ptr),
    result_mmb_len: () => regions.mmb.len,
  };
  const compiler = await loadCompiler({ instance: { exports } });
  const result = compiler.compile("theory", "proof");
  assert.deepEqual(seen, ["theory", "proof"]);
  assert.equal(result.ok, true);
  assert.deepEqual([...result.mmbBytes], [4, 5, 6]);
  assert.equal(freed.length, 2);
}

// --- verifier --------------------------------------------------------------

{
  const mock = mockInstance("verify_pair", { failAllocAt: 2 });
  const verifier = await loadVerifier({ instance: mock.instance });
  assert.throws(() => verifier.verifyPair("mm0", new Uint8Array([9])), {
    message: "WebAssembly allocation failed",
  });
  assert.equal(mock.liveCount(), 0, "first input leaked after alloc failure");
}

{
  const mock = mockInstance("verify_pair", { call: trap });
  const verifier = await loadVerifier({ instance: mock.instance });
  assert.throws(
    () => verifier.verifyPair("mm0", new Uint8Array([9])),
    WebAssembly.RuntimeError,
  );
  assert.equal(mock.liveCount(), 0, "inputs leaked after a trap");
}

{
  // A typed-array view with an offset is sent as exactly its bytes, and the
  // result is read after the call.
  let seen = null;
  const mock = mockInstance("verify_pair", {
    call: (inputs) => {
      seen = inputs.map((bytes) => [...bytes]);
      return { json: '{"ok":true,"theorems":2}' };
    },
  });
  const verifier = await loadVerifier({ instance: mock.instance });
  const backing = new Uint8Array([0, 0, 7, 8, 9]);
  const view = new DataView(backing.buffer, 2, 3);
  const result = verifier.verifyPair("T", view);
  assert.deepEqual(seen, [[84], [7, 8, 9]]);
  assert.equal(result.ok, true);
  assert.equal(result.theorems, 2);
  assert.equal(mock.liveCount(), 0);
  assert.throws(() => verifier.verifyPair("T", "not bytes"), TypeError);
  assert.equal(mock.liveCount(), 0);
}

// --- lsp -------------------------------------------------------------------

// A server around a mock instance that writes through the server's imports.
function mockLsp(options) {
  const server = new LspServer();
  const mock = mockInstance("process_lsp_message", {
    ...options,
    imports: server.imports,
  });
  server.attach(mock.instance);
  return { server, mock };
}

{
  const { server, mock } = mockLsp({ call: trap });
  assert.throws(() => server.process({ jsonrpc: "2.0" }), WebAssembly.RuntimeError);
  assert.equal(mock.liveCount(), 0, "input leaked after a trap");
  // The trap does not leave the server thinking it is still busy.
  assert.throws(() => server.process("{}"), WebAssembly.RuntimeError);
}

{
  const { server, mock } = mockLsp({ failAllocAt: 1 });
  assert.throws(() => server.process("{}"), {
    message: "WebAssembly allocation failed",
  });
  assert.equal(mock.liveCount(), 0);
}

{
  // A failed call with no output throws, the server stays usable, and what
  // the server writes reaches the subscribers while the call runs.
  let calls = 0;
  const received = [];
  const { server, mock } = mockLsp({
    call: () => {
      calls += 1;
      if (calls === 1) return { ok: 0 };
      return {
        ok: 1,
        writes: ['{"id":1}', '{"id":2}'],
      };
    },
  });
  server.setLocale("de");
  assert.throws(() => server.process("{}"), { message: "LSP message failed" });
  assert.equal(mock.liveCount(), 0);
  // Each message arrives while the call that wrote it still runs.
  const duringCall = [];
  server.subscribe((message) => {
    received.push(message);
    duringCall.push(server.writing !== null);
  });
  assert.deepEqual(server.send("{}"), ['{"id":1}', '{"id":2}']);
  assert.deepEqual(received, ['{"id":1}', '{"id":2}']);
  assert.deepEqual(duringCall, [true, true]);
  assert.equal(mock.liveCount(), 0);
  // `process` returns what was written and tells no subscriber.
  assert.deepEqual(server.process("{}"), ['{"id":1}', '{"id":2}']);
  assert.equal(received.length, 2);
}

{
  // What a subscriber sends while a message is being handled waits until
  // it is done, rather than re-entering the wasm, and so does a reset.
  const log = [];
  let depth = 0;
  const { server, mock } = mockLsp({
    call: ([bytes]) => {
      const text = new TextDecoder().decode(bytes);
      log.push(`handle ${text}`);
      return { writes: text === "open" ? ["ask", "told"] : [`re: ${text}`] };
    },
  });
  const process = server.exports.process_lsp_message;
  server.exports.process_lsp_message = (...args) => {
    assert.equal(depth, 0, "the wasm was re-entered");
    depth += 1;
    try {
      return process(...args);
    } finally {
      depth -= 1;
    }
  };
  server.exports.reset_lsp_server = () => {
    assert.equal(depth, 0, "reset while a message was being handled");
    log.push("reset");
  };
  server.subscribe((message) => {
    log.push(`got ${message}`);
    if (message !== "ask") return;
    assert.deepEqual(server.send("answer"), []);
    server.reset();
    assert.deepEqual(server.send("again"), []);
    assert.throws(() => server.process("{}"), /busy/);
  });
  assert.deepEqual(server.send("open"), ["ask", "told"]);
  assert.deepEqual(log, [
    "handle open",
    "got ask",
    "got told",
    "handle answer",
    "got re: answer",
    "reset",
    "handle again",
    "got re: again",
  ]);
  assert.equal(mock.liveCount(), 0);
}

{
  // A message that fails does not lose the ones queued behind it.
  const handled = [];
  const { server } = mockLsp({
    call: ([bytes]) => {
      const text = new TextDecoder().decode(bytes);
      handled.push(text);
      return text === "open" ? { ok: 1, writes: ["ask"] } : { ok: text === "bad" ? 0 : 1 };
    },
  });
  server.subscribe(() => {
    server.send("bad");
    server.send("good");
  });
  assert.throws(() => server.send("open"), { message: "LSP message failed" });
  assert.deepEqual(handled, ["open", "bad", "good"]);
}

{
  // A file without a version is refused where it is given, and none of the
  // files given with it is kept or posted.
  const files = [
    { path: "/a.mm0", text: "", version: 0 },
    { path: "/b.mm0", text: "" },
  ];
  const { server } = mockLsp({});
  assert.throws(() => server.setFiles(files), TypeError);
  assert.equal(server.files.size, 0);
  const posted = [];
  const worker = new WorkerLspServer({
    addEventListener() {},
    postMessage: (data) => posted.push(data),
  });
  assert.throws(() => worker.setFiles(files), TypeError);
  assert.deepEqual(posted, []);
  worker.setFiles([{ path: "/a.mm0", text: null }]);
  assert.equal(posted.length, 1);
}

{
  // A subscriber's error does not cut the message short: every write is
  // handed on, and the error is thrown once the call returns.
  const { server } = mockLsp({ call: () => ({ writes: ['{"id":1}', '{"id":2}'] }) });
  const received = [];
  server.subscribe((message) => {
    received.push(message);
    throw new Error("subscriber failed");
  });
  assert.throws(() => server.send("{}"), { message: "subscriber failed" });
  assert.deepEqual(received, ['{"id":1}', '{"id":2}']);
  assert.equal(server.writing, null);
}

{
  // The loader cannot wire a ready instance, and says so.
  const { loadLspServer } = await load("lsp");
  await assert.rejects(loadLspServer({ instance: {} }), /attach/);
}

console.log("Package wasm hosting frees its inputs on every exit path.");
