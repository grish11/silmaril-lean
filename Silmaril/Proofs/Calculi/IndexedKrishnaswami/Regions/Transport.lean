module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Arrows

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions

open _root_.SSA.Indexed.MLIR.Regions _root_.SSA.Indexed.MLIR.Regions.Observable
open Silmaril.MLIR.Institution (Assignment Model)

variable {S : Vocabulary} {M N : Model S} (b : Presentation) {n m : Nat}
    {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

theorem encoded_iff (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment M.carrier Γ) (l : Nat) (y : Assignment M.carrier Δ) :
    Silmaril.MLIRSSA.exits (standard M) (data ∘ Γ) (b.native (b.blocks u)) x l (encodeData M y) ↔
      l = 0 ∧ y = run M u x := by
  rw [b.native_blocks]
  apply (Silmaril.MLIRSSA.region_eval_iff (standard M) (lower u) x l _).trans
  refine and_congr_right fun _ => ?_
  apply (Silmaril.MLIRSSA.encode_injective (standard M)).eq_iff.trans
  exact iff_of_eq (congrArg (Eq y) (funext fun i => denote_direct M (u i) x))

theorem transports_iff (f : Maps M N) : Transports b f ↔ Commutes f := by
  constructor
  · intro h n m Γ Δ u x
    exact ((encoded_iff b N u _ _ _).mp
      (h (b.blocks u) x 0 (run M u x) ((encoded_iff b M u _ _ _).mpr ⟨rfl, rfl⟩))).2
  · intro h n m Γ Δ v x l y hr
    obtain ⟨u, rfl⟩ := b.blocks.surjective v
    obtain ⟨rfl, rfl⟩ := (encoded_iff b M u x l y).mp hr
    exact (encoded_iff b N u _ _ _).mpr ⟨rfl, h u x⟩

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions
