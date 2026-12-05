module

public import Silmaril.Wasm.Wax.Compile.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Theory


open Silmaril.Wasm Silmaril.Wasm.Wax Silmaril.Wasm.Binary.Core

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The binary of a compiled module is the certified encoder's output on some module. -/
theorem toWasm_encodes {m : Wax.Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w bs, Binaryen.Exe.encodeModule? w = .ok bs ∧ b = ⟨bs.toArray⟩ := by
  unfold toWasm at h
  obtain ⟨w, -, h⟩ := except_bind_ok h
  unfold encodeLowered at h
  obtain ⟨bs, hbs, h⟩ := except_bind_ok h
  exact ⟨w, bs, hbs, (Except.ok.inj h).symm⟩

/-- **Read-back of compiled binaries.** -/
theorem toWasm_decode? {m : Wax.Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lower m = .ok w) : (decode? b = some w ↔ WithinLocalsLimit w) ∧
      (decode? b = none ↔ ¬ WithinLocalsLimit w) := by
  obtain ⟨w', hw', he⟩ := toWasm_sound h
  have e : w = w' := Except.ok.inj (hw.symm.trans hw')
  subst e
  refine ⟨by rw [decode?_eq_some_iff']; exact ⟨fun h => h.2, fun hl => ⟨he, hl⟩⟩, ?_⟩
  rw [decode?_eq_none_iff]
  exact ⟨fun h hl => h w he hl, fun h w'' he'' hl => h (Binary.Core.functional he'' he ▸ hl)⟩

/-- **Canonicity.** A compiled binary is a fixed point of `canonical?`. -/
theorem toWasm_canonical? {m : Wax.Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lower m = .ok w) (hmax : WithinLocalsLimit w) : canonical? b = some b.data.toList := by
  obtain ⟨w', bs, hbs, rfl⟩ := toWasm_encodes h
  obtain ⟨w'', hw'', he⟩ := toWasm_sound h
  have e : w = w'' := Except.ok.inj (hw.symm.trans hw'')
  subst e
  have hb : Binary.Core.Encodes (⟨bs.toArray⟩ : ByteArray).data.toList w' := by
    rw [toArray_data]; exact Binaryen.Exe.encodeModule?_sound hbs
  have e' : w = w' := Binary.Core.functional he hb
  subst e'
  simpa using canonical?_canonical? hbs hmax

/-- **Conformance by decoding.** A binary `r` (for example the reference compiler's output)
decodes like the compiled binary exactly when it encodes the lowered module. -/
theorem toWasm_conforms_iff {m : Wax.Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lower m = .ok w) (hmax : WithinLocalsLimit w) (r : ByteArray) :
    decode? r = decode? b ↔ Binary.Core.Encodes r.data.toList w := by
  rw [((toWasm_decode? h hw).1).mpr hmax]
  exact decode?_eq_some_iff hmax

end Silmaril.Proofs.Wasm.Wax.Theory
