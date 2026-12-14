module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms

public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- The production Core decoder returns the specified table. A types-only
module has no functions to which the decoder's locals limit could apply. -/
theorem core_decode (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Wasm.Binary.Core.Decode.decodeModule (typesBytes pre post) = .ok (coreModule pre post hs) :=
  Wasm.Binary.Core.Decode.decodeModule_complete (core_grammar pre post hs) (by simp [coreModule])

/-- Production on both paths from the same ordinary bytes. The extended reader
returns a types-only payload with empty metadata. The certified input carries
the exact Core module and its empty import/export interface. -/
theorem recovery (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    let b := typesBytes pre post
    let t := typesModule pre post
    let m := coreModule pre post hs
    Binary.moduleBytes t = .ok b ∧
      decodeModule b = .ok { output := { payload := t }, layout := [(1, none)] } ∧
      (∀ cd, Validate.checkModule t cd = .ok) ∧
      Wasm.Validation.validate? m = some ⟨[], []⟩ ∧
      ∃ v, Decompile.Input.ofBytes b = .ok v ∧ v.module = m ∧ v.type = ⟨[], []⟩ := by
  obtain ⟨w, d, a⟩ := module_readback pre post hs
  have h := core_valid pre post hs
  obtain ⟨v, hv, hm⟩ := Decompile.Input.ofBytes_complete (core_decode pre post hs) ⟨_, h⟩
  exact ⟨w, d, a, Wasm.Validation.validate?_complete h, v, hv, hm, v.ok.unique (hm.symm ▸ h)⟩

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
