# Run Forth in a resident Wasm interpreter

The [Node host](../../../tools/forth-engine/) runs Forth text on the
[Core engine](../../../Silmaril/Wasm/Execution/ForthEngine/README.md).
Lean builds the interpreter once per dictionary and resource policy.
A new program is data loaded through the Core exports.

Use the repository's pinned Lean toolchain and Node 22 or newer. From the
repository root, build the runtime imports once.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Providers.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes \
  +Silmaril.Wasm.Execution.ForthEngine.Source.Defs
node tools/forth-engine/run.mjs examples/wasm-demos/forth-engine/gcd.fth
node tools/forth-engine/run.mjs --registered --dict signed --text '17 3 /mod'
```

The first command after the build leaves 21. The second leaves 5 on top
of 2. Run `node tools/forth-engine/run.mjs --help` for all options.
