// `./host.js` is copied in by `build.zig` from `web/packages/shared/host.js`;
// the package is only runnable from a built tree (`zig build web-packages`).
import {
  encodeText,
  instantiateWasm,
  readText,
  setLocale,
  withInputs,
} from "./host.js";

export const defaultWasmUrl = new URL("./lsp.wasm", import.meta.url);
export const defaultWorkerUrl = new URL("./worker.js", import.meta.url);

// The server hands each message to the host as it writes it
// (`env.lsp_write`), so a long check's progress arrives while the check runs.
// `imports` are the functions the wasm needs; a caller that instantiates it
// itself passes them and then `attach`es the instance.
export class LspServer {
  constructor() {
    this.exports = null;
    this.subscribers = new Set();
    // Where the message being handled sends what the server writes.
    this.writing = null;
    // Calls a subscriber made while a message was being handled, to run
    // once it is done.
    this.queue = [];
    // The files the server reads in place of a disk (`setFiles`): path ->
    // { bytes, version }.
    this.files = new Map();
    this.imports = {
      env: {
        lsp_write: (ptr, len) => {
          this.writing?.(readText(this.exports, ptr, len));
        },
        lsp_clock_ms: () => performance.now(),
        lsp_file_version: (ptr, len) => {
          const file = this.files.get(readText(this.exports, ptr, len));
          return file ? file.version : -1;
        },
        lsp_file_read: (ptr, len, dest, destLen) => {
          const file = this.files.get(readText(this.exports, ptr, len));
          if (!file) return -1;
          const count = Math.min(file.bytes.length, destLen >>> 0);
          new Uint8Array(this.exports.memory.buffer, dest >>> 0, count)
            .set(file.bytes.subarray(0, count));
          return file.bytes.length;
        },
      },
    };
  }

  // Give the server files it reads as from a disk: imports and includes
  // that no open document answers. Each entry is `{ path, text, version }`
  // with `path` the URI's path (`file:///lib/a.mm0` is `/lib/a.mm0`) and
  // `version` a non-negative integer to raise whenever `text` changes; a
  // `text` of null removes the file. The server reads a file again when
  // its version has changed, the next time it joins a root that uses it.
  setFiles(files) {
    checkFileVersions(files);
    for (const { path, text, version } of files) {
      if (text === null) {
        this.files.delete(path);
      } else {
        this.files.set(path, { bytes: encodeText(text), version });
      }
    }
  }

  attach(instance) {
    this.exports = instance.exports;
    return this;
  }

  subscribe(handler) {
    this.subscribers.add(handler);
  }

  unsubscribe(handler) {
    this.subscribers.delete(handler);
  }

  // Handle `message`, handing each message the server writes to the
  // subscribers as it is written. Returns them all. A subscriber may send
  // too, to answer the server or to ask it more: that message waits until
  // this one is done, and its call returns nothing.
  send(message) {
    return this.whenIdle(() => this.handle(message, (output) => this.emit(output))) ?? [];
  }

  // Handle `message` and return what the server wrote, telling no one. A
  // subscriber cannot call it, as the answer could not be returned in time.
  process(message) {
    return this.handle(message, null);
  }

  // Run `call`, or queue it when a message is being handled: subscribers
  // run inside the wasm, which cannot be entered again. Every queued call
  // runs, in order, even when an earlier one throws; the first error is
  // thrown at the end.
  whenIdle(call) {
    if (this.writing) {
      this.queue.push(call);
      return undefined;
    }
    let failure = null;
    const attempt = (next) => {
      try {
        return next();
      } catch (error) {
        failure ??= { error };
        return undefined;
      }
    };
    const result = attempt(call);
    while (this.queue.length > 0) attempt(this.queue.shift());
    if (failure) throw failure.error;
    return result;
  }

  handle(message, onWrite) {
    if (this.writing) throw new Error("LSP server is busy with a message");
    const inputText = typeof message === "string"
      ? message
      : JSON.stringify(message);
    const written = [];
    // A subscriber's error would unwind the wasm halfway through the
    // message; it is thrown once the message is handled instead.
    let failure = null;
    return withInputs(this.exports, [encodeText(inputText)], (input) => {
      this.writing = (output) => {
        written.push(output);
        try {
          onWrite?.(output);
        } catch (error) {
          failure ??= { error };
        }
      };
      let ok;
      try {
        ok = this.exports.process_lsp_message(input.ptr, input.len);
      } finally {
        this.writing = null;
      }
      if (failure) throw failure.error;
      if (!ok && written.length === 0) {
        throw new Error("LSP message failed");
      }
      return written;
    });
  }

  // End the session: the server forgets the open documents and waits for a
  // new `initialize`. From a subscriber, once the message being handled is
  // done.
  reset() {
    this.whenIdle(() => this.exports.reset_lsp_server());
  }

  // Select the diagnostic language ("en", "de") for all subsequent requests.
  // Unknown locales are ignored (the server stays on its current locale).
  setLocale(locale) {
    setLocale(this.exports, locale);
  }

  emit(message) {
    for (const handler of this.subscribers) {
      handler(message);
    }
  }
}

// Throws unless each file with a text has a version. The check comes before
// any file is stored, or posted to a worker, which could not tell the caller.
function checkFileVersions(files) {
  for (const { path, text, version } of files) {
    if (text !== null && (!Number.isSafeInteger(version) || version < 0)) {
      throw new TypeError(`file version must be a non-negative integer: ${path}`);
    }
  }
}

export async function loadLspServer(options = {}) {
  if (options.instance) {
    throw new Error(
      "loadLspServer cannot wire a ready instance: instantiate lsp.wasm " +
        "with `new LspServer().imports` and `attach` it",
    );
  }
  const server = new LspServer();
  const imports = { ...options.imports, env: server.imports.env };
  server.attach(await instantiateWasm({ ...options, imports }, defaultWasmUrl));
  if (options.locale) server.setLocale(options.locale);
  return server;
}

// A drop-in `Transport` (send/subscribe/unsubscribe) for `@codemirror/lsp-client`
// that runs the wasm server in a Web Worker. Identical wire behavior to
// `LspServer`, but `send` posts to the worker and server output arrives
// asynchronously as messages — so a long proof search never blocks the caller's
// thread. Note this does not make an in-flight search *interruptible*: the worker
// processes messages one at a time and runs each synchronously, so a
// `$/cancelRequest` only takes effect once the current search returns (bounded by
// the search's own budget). The win is that the page stays responsive meanwhile.
export class WorkerLspServer {
  constructor(worker) {
    this.worker = worker;
    this.subscribers = new Set();
    this.readyError = null;
    let resolveReady;
    let rejectReady;
    this.ready = new Promise((resolve, reject) => {
      resolveReady = resolve;
      rejectReady = reject;
    });

    worker.addEventListener("message", (event) => {
      const data = event.data;
      if (!data) return;
      if (data.type === "message") {
        this.emit(data.message);
      } else if (data.type === "ready") {
        resolveReady(this);
      } else if (data.type === "error") {
        this.readyError = new Error(data.error);
        rejectReady(this.readyError);
      }
    });
    worker.addEventListener("error", (event) => {
      this.readyError = new Error(event.message || "LSP worker failed");
      rejectReady(this.readyError);
    });
  }

  send(message) {
    const text = typeof message === "string" ? message : JSON.stringify(message);
    this.worker.postMessage({ type: "send", message: text });
  }

  subscribe(handler) {
    this.subscribers.add(handler);
  }

  unsubscribe(handler) {
    this.subscribers.delete(handler);
  }

  reset() {
    this.worker.postMessage({ type: "reset" });
  }

  setLocale(locale) {
    this.worker.postMessage({ type: "locale", locale: String(locale) });
  }

  // `LspServer.setFiles`, in the worker.
  setFiles(files) {
    checkFileVersions(files);
    this.worker.postMessage({ type: "files", files });
  }

  emit(message) {
    for (const handler of this.subscribers) {
      handler(message);
    }
  }

  terminate() {
    this.worker.terminate();
  }
}

// Spawn the worker-hosted LSP server and resolve once its wasm is instantiated
// (so a load failure surfaces as a rejection rather than a silently dead
// transport). This API is browser-only: it expects a Web Worker with the
// browser's event interface, not `node:worker_threads`. Pass `options.worker`
// to supply a preconstructed Web Worker, or `options.workerUrl` to override
// where it is loaded from.
export async function loadLspServerWorker(options = {}) {
  const spawned = options.worker
    ? null
    : spawnWorker(options.workerUrl ?? defaultWorkerUrl);
  const server = new WorkerLspServer(options.worker ?? spawned.worker);
  // Queued behind any earlier messages by the worker, so ordering holds
  // even before the wasm finishes instantiating.
  if (options.locale) server.setLocale(options.locale);
  try {
    await server.ready;
  } finally {
    // The blob only has to survive until the worker script has been fetched.
    // Revoking after `ready` (rather than right after construction) keeps us
    // clear of the spec's "fetch the worker script in parallel" wording.
    if (spawned?.objectUrl) URL.revokeObjectURL(spawned.objectUrl);
  }
  return server;
}

// Browsers refuse to construct a Worker from a cross-origin script, and CORS
// does not lift that — so loading this package straight from a CDN (esm.sh,
// unpkg) would leave the worker transport unusable. The way around it is the
// module-worker analogue of the classic cross-origin `importScripts` trick:
// build the worker from a *same-origin* blob whose only job is to `import` the
// real URL. The blob inherits the page's origin, so construction is allowed,
// while the import inside is an ordinary cross-origin module fetch that the CDN
// serves with permissive CORS. `import.meta.url` inside the worker stays the
// real URL, so its `./lsp.wasm` sibling still resolves back to the CDN.
//
// Pages that do this need `worker-src blob:` in their CSP (plus the CDN host in
// `script-src`/`connect-src`).
function spawnWorker(url) {
  const remote = crossOriginHttpUrl(url);
  if (remote === null) {
    return { worker: new Worker(url, { type: "module" }), objectUrl: null };
  }
  const bootstrap = `import ${JSON.stringify(remote)};`;
  const objectUrl = URL.createObjectURL(
    new Blob([bootstrap], { type: "text/javascript" }),
  );
  return { worker: new Worker(objectUrl, { type: "module" }), objectUrl };
}

// The absolute form of `url` when it is an http(s) URL on another origin, else
// null. Restricted to http(s) so that same-origin URLs, and opaque schemes a
// caller may have built the worker script from themselves (`blob:`, `data:`),
// keep going down the direct path.
function crossOriginHttpUrl(url) {
  const here = globalThis.location;
  if (!here) return null;
  try {
    const resolved = new URL(url, here.href);
    if (resolved.origin === here.origin) return null;
    if (resolved.protocol !== "http:" && resolved.protocol !== "https:") {
      return null;
    }
    return resolved.href;
  } catch {
    return null;
  }
}
