module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteEntryThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Canonical

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
open Wasm.Binary.Core Frame.Wire

theorem normal_form {F : Frame} {name xs ws} (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length < 2 ^ 32) (b : ByteArray) :
    let code := Fold.flattenList xs
    canonical? b = some (canonical F name code) ↔
      Encodes b.data.toList (F.core name code) ∧ F.locals.length ≤ 50000 := by
  have he := canonical_encode h hf hl
  constructor
  · intro hc
    obtain ⟨m, hd, hm⟩ := canonical?_eq_some_iff.mp hc
    cases encodeModule?_injective hm he
    exact ⟨decode?_sound hd, (F.within _ _).mp (decode?_withinLocalsLimit hd)⟩
  · rintro ⟨hb, hmax⟩
    exact canonical?_of_encodes hb ((F.within _ _).mpr hmax) he

theorem from_canonical {F : Frame} {name xs ws} (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000) :
    let code := Fold.flattenList xs
    let bs := canonical F name code
    ∃ text p out, Frame.FromBytes ⟨bs.toArray⟩ (F.core name code) (F.ast name ws) text p out ∧
      (RoundTrip.compileCore p >>= Wasm.Binaryen.Exe.encodeModule?) = .ok bs := by
  have he := canonical_encode h hf (by omega)
  have hg := Wasm.Binaryen.Exe.encodeModule?_sound he
  obtain ⟨s, p, out, path⟩ := (Frame.fromBytes_iff name h
    ⟨(canonical F name (Fold.flattenList xs)).toArray⟩).mpr ⟨by simpa using hg, hl⟩
  exact ⟨s, p, out, path, by rw [path.compile]; exact he⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
