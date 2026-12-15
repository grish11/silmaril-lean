module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Frame
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Maps
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Write
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.CoreCheck
import Silmaril.Wasm.Binary.Core.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire
open Silmaril.Wasm.Binary.Core (Encodes WithinLocalsLimit decode?_complete)

private theorem certify {p o b} (shape : o = plainOutput p ∨ Produced p o) (hf : GuardedLoops.Fits p)
    (hw : Binary.outputBytes o = .ok b) (enc : Encodes b.data.toList (moduleCore p)) : Written p o b := by
  have payload : o.payload = target p := by rcases shape with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl
  have ok := validated p hf
  have inv := (GuardedLoops.inverse_iff _ p).mpr ⟨hf, rfl⟩
  refine ⟨payload, hw, enc, payload ▸ project p hf, ok, Silmaril.Wasm.Validation.validate_sound ok, ?_⟩
  intro lim
  have ok : WithinLocalsLimit (moduleCore p) := by simpa [WithinLocalsLimit, moduleCore]
  have hc := decode?_complete enc ok
  exact ⟨hc, readWax shape hf lim hw, by simp [hc, inv]⟩

theorem stripped {p} (hc : CodeFits p) : Written p (plainOutput p) (bare p) := by
  obtain ⟨hw, enc⟩ := plain hc
  exact certify (.inl rfl) (indices hc) hw enc

theorem defaultWrite {p o} (h : Produced p o) (hc : CodeFits p) (hn : NamesFit o) :
    Written p o (named p o) := by
  obtain ⟨x, ts, hx, ht, rfl⟩ := h
  obtain ⟨hw, enc⟩ := withNames hc hn (namesOk ht hn)
  exact certify (.inr ⟨x, ts, hx, ht, rfl⟩) (indices hc) hw enc

open Silmaril.Wasm.Binary.Core

theorem exactLimit {p o b} (h : Written p o b) :
    (Readback p o b ↔ count p ≤ 50000) ∧ (decode? b = none ↔ 50000 < count p) := by
  have cond : WithinLocalsLimit (moduleCore p) ↔ count p ≤ 50000 := by
    simp [WithinLocalsLimit, moduleCore, Decode.maxLocals]
  obtain ⟨ok, no⟩ := decode?_of_encodes h.encodes
  rw [cond] at ok no
  exact ⟨⟨fun r => ok.mp r.core, h.readback⟩, by simpa using no⟩

theorem bytesInverse (b : ByteArray) (p : Plan) :
    (decode? b).bind GuardedLoops.inverse? = some p ↔
      GuardedLoops.Fits p ∧ count p ≤ 50000 ∧ Encodes b.data.toList (moduleCore p) := by
  simp only [Option.bind_eq_some_iff, GuardedLoops.inverse_iff]
  have cond : WithinLocalsLimit (moduleCore p) ↔ count p ≤ 50000 := by
    simp [WithinLocalsLimit, moduleCore, Decode.maxLocals]
  simp [decode?_eq_some_iff', cond, and_comm]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
