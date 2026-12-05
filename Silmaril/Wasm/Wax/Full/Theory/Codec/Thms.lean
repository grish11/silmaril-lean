module

public import Silmaril.Wasm.Wax.Compile.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Theory.Codec

/-! # Wax: read-back and canonicity of compiled binaries

Codec laws for the Wax compiler's binary output, from the completeness of the repository's
Core 3.0 decoder (`Binary.Core.decode?_eq_some_iff'`, `docs/projects/wasm-binary-readback.md`).
They hold for whatever module `toWasm` encodes. They use only `toWasm_sound` (the binary
encodes the lowered module) and the shape `toWasm = encodeLowered ∘ …`, so they apply with or
without a validation gate before encoding.

* `toWasm_decode?`: decoding the binary returns the lowered module exactly when that module
  is within the decoder's locals limit (`Binary.Core.WithinLocalsLimit`, at most 50 000
  locals per function), and fails otherwise. This is a run of the decoder, not a comparison
  of outputs.
* `toWasm_canonical?`: the binary is canonical (a fixed point of `Binary.Core.canonical?`).
* `toWasm_conforms_iff`: a binary `r`, such as the reference compiler's output with its `name`
  section, decodes like the compiled binary exactly when `r` encodes the lowered module. The
  equivalence is the grammar's, so custom sections, LEB128 widths and optional encoding forms
  are erased.

The theorems quantify over `lower m = .ok w`, the unchecked lowering. Where a validation gate
is in place, `toWasm_sound` still gives that `w`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Theory

open Silmaril.Wasm Silmaril.Wasm.Wax Silmaril.Wasm.Binary.Core

/-- The binary of a compiled module is the certified encoder's output on some module. -/
theorem toWasm_encodes {m : Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w bs, Binaryen.Exe.encodeModule? w = .ok bs ∧ b = ⟨bs.toArray⟩ :=
  Proofs.Wasm.Wax.Theory.toWasm_encodes h

/-- **Read-back of compiled binaries.** -/
theorem toWasm_decode? {m : Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lower m = .ok w) : (decode? b = some w ↔ WithinLocalsLimit w) ∧
      (decode? b = none ↔ ¬ WithinLocalsLimit w) :=
  Proofs.Wasm.Wax.Theory.toWasm_decode? h hw

/-- **Canonicity.** A compiled binary is a fixed point of `canonical?`. -/
theorem toWasm_canonical? {m : Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lower m = .ok w) (hmax : WithinLocalsLimit w) : canonical? b = some b.data.toList :=
  Proofs.Wasm.Wax.Theory.toWasm_canonical? h hw hmax

/-- **Conformance by decoding.** A binary `r` (for example the reference compiler's output)
decodes like the compiled binary exactly when it encodes the lowered module. -/
theorem toWasm_conforms_iff {m : Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lower m = .ok w) (hmax : WithinLocalsLimit w) (r : ByteArray) :
    decode? r = decode? b ↔ Binary.Core.Encodes r.data.toList w :=
  Proofs.Wasm.Wax.Theory.toWasm_conforms_iff h hw hmax r

end Silmaril.Wasm.Wax.Theory
