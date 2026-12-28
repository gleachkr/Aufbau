# Install and run

You do not need to install Aufbau to work through the opening chapters. The
interactive cells run the compiler and language server in your browser.
Install the native tools when you want to work with files on disk, script a
build, or verify an MMB file independently.

## With Nix

With Nix and flakes enabled, you can let Nix obtain or build the tools. Open
a shell with both commands on your `PATH`:

```sh
nix shell github:gleachkr/Aufbau
```

or install them into your profile:

```sh
nix profile install github:gleachkr/Aufbau
```

Either way you get the `abc` and `mm0-zig` commands directly — where the
rest of this chapter writes `zig-out/bin/abc`, just type `abc`. The
repository's flake also provides a development shell (`nix develop`) with
the required Zig version and other build tools. Use it if you prefer to
build from source, as described below.

## Requirements

Building Aufbau requires:

- Git
- Zig 0.17.0

Clone the repository, including its submodules, and make a release build:

```sh
git clone --recurse-submodules https://github.com/gleachkr/Aufbau.git
cd Aufbau
zig build -Doptimize=ReleaseFast
```

The build installs two programs under `zig-out/bin/`: `abc` compiles an MM0
theory and an Aufbau proof script to MMB; `mm0-zig` verifies an MMB file
against its MM0 source. Check that both programs run:

```sh
zig-out/bin/abc --version
zig-out/bin/mm0-zig --version
```

## Compile a proof

An Aufbau project has two source files. The `.mm0` file declares the theory
and the statements to prove. The `.auf` file gives their proofs.

Create `hello.mm0`:

```
delimiter $ ( ) $;
provable sort wff;
term imp (a b: wff): wff; infixr imp: $->$ prec 25;
axiom h1 (a b: wff): $ a -> (b -> a) $;
theorem weaken (p q: wff): $ p -> (q -> p) $;
```

This declares a provable sort of propositions, an implication constructor
written infix as `->`, the weakening axiom `h1`, and a theorem to prove —
weakening restated for the propositions `p` and `q`.

Create `hello.auf`:

```
weaken
------
l1: $ p -> (q -> p) $ by h1
```

The block named `weaken` supplies the proof of the corresponding theorem in
the MM0 file. Its only line states the goal and cites the axiom; the
compiler infers the instantiation.

Compile the pair:

```sh
zig-out/bin/abc compile hello.mm0 hello.auf hello.mmb
```

A successful compile writes `hello.mmb` and prints nothing. The MMB file is
the compact binary proof consumed by the verifier.

## Verify the result

Run the verifier separately:

```sh
zig-out/bin/mm0-zig hello.mmb < hello.mm0
```

It should print:

```
Verification successful!
```

`mm0-zig` takes the MMB path as its argument and reads the matching MM0 source
from standard input.

## Theories in several files

An `.mm0` file can import another one:

```
import "prop.mm0";
theorem weaken (p q: wff): $ p -> (q -> p) $;
```

The path is relative to the importing file. The compiler replaces the
`import` statement with the text of the imported file, so everything
`prop.mm0` declares is available from that point on. Imports nest, and a
file reached by two routes is included once, where it is first reached. A
file that imports itself, directly or through others, is an error.

Proof files follow the theory files by name: when `prop.mm0` has theorems
to prove, put their proofs in `prop.auf` next to it, and the compiler
reads it along with the proofs of the file that imports it. A file that
declares only sorts, terms, notation, and axioms needs no `.auf` at all.

```sh
zig-out/bin/abc compile main.mm0 main.auf main.mmb
```

An `include` line can be used to splice a secondary file of proof-local items 
(lemmas, local definitions, notation) into a given `.auf` file:

```
include "lemmas/weaken.auf";

weaken_twice
------------
l1: $ b -> a $ by weaken [#1]
```

The path is relative to the including file. The included items are visible from 
the `include` on, as if written there. A file may be included only once in a 
proof development; a second `include` of it is an error.

`import` is a convention shared with mm0-rs, not part of MM0 itself, so a
verifier requires that imports be flattened into a single file. `abc join` 
follows imports to generate a flattened single-file mm0:

```sh
zig-out/bin/abc join main.mm0 | zig-out/bin/mm0-zig main.mmb
```

`abc join main.mm0 joined.mm0` writes it to a file instead.

The language server also resolves `import` and`include`, first against the 
documents open in the editor, so unsaved edits to a library count, and then 
against files on disk. Diagnostics appear on the file they belong to: an error 
inside an imported file appears there, and an import that cannot be followed is 
reported on its statement while the rest of the file is still checked. Editing 
a library re-checks the files that import it. In the browser there is no disk: 
the editor components fetch each imported file over HTTP (relative to the page 
for inline sources, to the file's own URL for sources loaded from one) and 
hand it to the compiler and the language server; other hosts supply a library 
by opening it as a document under the URI its `import` resolves to.

## Search from the command line

`abc compile` requires finished proofs, and rejects any proof script that
contains a search placeholder such as `auto?`. To make it possible to use 
search in scripts and CI, `abc search` runs search placeholders. If you change the line in `hello.auf` to

```
l1: $ p -> (q -> p) $ by auto?
```

and run

```sh
zig-out/bin/abc search hello.mm0 hello.auf
```

You'll see one record per placeholder, with a generated proof:

```
hello.auf:3  weaken l1  auto?  found
  h1
1 found, 0 missed
```

A search that doesn't find anything prints the retry its failure report 
suggests, and `abc search` then exits with status 4. `--fill` writes the proof script to standard output with every proof found in place, and `abc compile` reads the proof script from standard input when it is given `-`:

```sh
zig-out/bin/abc search --fill hello.mm0 hello.auf \
  | zig-out/bin/abc compile hello.mm0 - hello.mmb
```

Further options search only one theorem or line (`--only`), set the default 
limits for search (`--depth`, `--budget`), apply a fixed number of retries 
(`--retry`), report what searches cost (`-v`), and print JSON (`--json`); `abc 
--help` lists them.

## Command-line help

The compiler also exposes the language server used by editor integrations:

```sh
zig-out/bin/abc lsp
```

It reports diagnostics and offers hover, completion, go to definition and
implementation, find references, highlighting of a name's other uses,
rename, the document outline, and the proof-search code actions. A rename
changes the theory's `.mm0` and `.auf` files and the files they import. It
is refused while part of the theory does not parse or the name is declared
twice, and it does not change other theories that import a renamed file.

A rename does not change the names a theory's `.lua` script uses; the next
check reports them.

For the complete current options, including diagnostic debugging and
treating warnings as errors, use:

```sh
zig-out/bin/abc --help
zig-out/bin/mm0-zig --help
```

