# `@aufbau/lsp`

This package runs the Aufbau language server as WebAssembly.

## Install

```sh
npm install @aufbau/lsp
```

## Direct server

`loadLspServer()` loads `lsp.wasm` and runs the server synchronously in the
calling JavaScript thread. The default loader supports browsers and Node:

```js
import { loadLspServer } from "@aufbau/lsp";

const server = await loadLspServer();
const responses = server.process({
  jsonrpc: "2.0",
  id: 1,
  method: "initialize",
  params: { capabilities: {} },
});
```

`send()` does the same and also hands each message to the subscribers
(`subscribe()`) as the server writes it, so a long check's `$/progress`
arrives while the check runs. A subscriber may call `send()` or `reset()`
itself, for example to answer a request from the server: the call takes
effect once the current message is done, and what the server writes then
goes to the subscribers. To instantiate `lsp.wasm` yourself, pass the
imports of a `new LspServer()` and `attach()` the instance:

```js
import { LspServer } from "@aufbau/lsp";

const server = new LspServer();
const { instance } = await WebAssembly.instantiate(bytes, server.imports);
server.attach(instance);
```

Long-running proof searches block the calling thread. In a browser, use the
worker transport when the page must remain responsive.

## Worker transport

`loadLspServerWorker()` is browser-only. It creates a module Web Worker and
expects the browser `Worker` event interface. It does not support Node's
`node:worker_threads` API.

```js
import { loadLspServerWorker } from "@aufbau/lsp";

const server = await loadLspServerWorker();
server.subscribe((message) => {
  console.log(message);
});
```

Node applications should use `loadLspServer()` unless they provide their own
adapter around `node:worker_threads`.

## Files, imports, and includes

The server tracks the documents the client opens (via `textDocument/didOpen`)
and resolves `import "other.mm0";` and `include "other.auf";` against
open documents, relative to the importing document's URI. So, for example, an 
`import "prelude.mm0";` in `file:///aufbau-editor/doc1.mm0` looks for 
`file:///aufbau-editor/prelude.mm0`. A proof file pairs with the theory
file at the corresponding path, and so does the Lua script with the theory's
own tactics: `doc1.lua` for `doc1.mm0`. A host that leaves the script out gets
an error at every call of one of its tactics.

An import that no open document answers is read from the files given with
`setFiles`, which stand in for a disk. Each open document is checked as a
root with everything it imports and includes, so open only the files being
edited and give the rest this way:

```js
server.setFiles([
  { path: "/aufbau-editor/prelude.mm0", text: preludeText, version: 1 },
]);
```

`path` is the URI's path, and `version` a non-negative integer to raise
whenever `text` changes: the server reads a file again when its version has
changed, the next time it checks a root that uses it. A change to such a
file does not by itself start a check. A `text` of `null` removes the file.
`WorkerLspServer` has the same `setFiles`, which copies the files into the
worker.

## Loading from a CDN

The package works as a plain `<script type="importmap">` entry — no bundler and
no build step:

```html
<script type="importmap">
  {
    "imports": {
      "@aufbau/lsp": "https://esm.sh/@aufbau/lsp"
    }
  }
</script>
<script type="module">
  import { loadLspServerWorker } from "@aufbau/lsp";

  const server = await loadLspServerWorker();
</script>
```

Browsers refuse to construct a Worker from a cross-origin script, and CORS does
not lift that. So when the package is served from another origin,
`loadLspServerWorker()` boots the worker from a same-origin `blob:` URL whose
only statement imports the real worker module. This is transparent to callers,
but a page that sets a Content-Security-Policy has to allow it:

```
worker-src blob:; script-src 'self' https://esm.sh; connect-src 'self' https://esm.sh
```

(`connect-src` covers the worker's `fetch` of `lsp.wasm`.) Passing your own
`options.worker` or `options.workerUrl` bypasses the blob path entirely.
