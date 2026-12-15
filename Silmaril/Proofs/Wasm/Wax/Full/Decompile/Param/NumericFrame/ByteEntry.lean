module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
open Silmaril.Wasm.Binary.Core (Encodes WithinLocalsLimit decode?)

theorem within (F : Frame) (name code) :
    WithinLocalsLimit (F.core name code) ↔ F.locals.length ≤ 50000 := by
  simp [WithinLocalsLimit, Frame.core, Frame.func, Wasm.Binary.Core.Decode.maxLocals]

theorem decode_iff (F : Frame) (name code) (b : ByteArray) :
    Wasm.Binary.Core.Decode.decodeModule b = .ok (F.core name code) ↔
      Encodes b.data.toList (F.core name code) ∧ F.locals.length ≤ 50000 := by
  rw [← within F name code, ← Wasm.Binary.Core.decode?_eq_some_iff']
  unfold decode?
  cases Wasm.Binary.Core.Decode.decodeModule b <;> simp

theorem fromBytes_iff {F : Frame} (name : String) {xs ws}
    (h : Body F.entry (.int F.result) xs ws) (b : ByteArray) :
    let m := F.core name (Fold.flattenList xs)
    (∃ text p out, Frame.FromBytes b m (F.ast name ws) text p out) ↔
      Encodes b.data.toList m ∧ F.locals.length ≤ 50000 := by
  constructor
  · rintro ⟨_, _, _, e⟩
    exact (decode_iff F name _ b).mp e.decode
  · intro enc
    have hd := (decode_iff F name _ b).mpr enc
    obtain ⟨hv, ha, s, p, _, o, hr, hp, hb, hl, _, _, ho, hm, hc, he⟩ := Frame.roundTrip name h
    obtain ⟨v, hi, eq⟩ := Input.ofBytes_complete hd hv
    refine ⟨s, p, o, hd, ⟨v, hi, eq⟩, hv, ?_, hr, hp, hb, hl, ho, hm, hc, he⟩
    simp only [Convert.decompileBytes, hi, eq, ha]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
