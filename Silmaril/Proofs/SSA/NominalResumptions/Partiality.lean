module

public import Silmaril.SSA.NominalResumptions.Partiality

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open ResumptionModel Partiality
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : NomSet A}

theorem partial_inj : Function.Injective (read (X := X)) := by
  rintro (x | u) (y | v) h
  · have e := Set.singleton_injective (congrArg Seg.Obs.ex h)
    exact congrArg Sum.inl (congrArg Prod.fst (emptyRestriction_injective (congrArg Prod.snd e)))
  · exact (show False from (congrArg Seg.Obs.inf h).mpr trivial).elim
  · exact (show False from (congrArg Seg.Obs.inf h).mp trivial).elim
  · rfl

theorem partial_natural (f : X ⟶ Y) (z : (partiality A).obj.monad.obj X) :
    read ((partiality A).obj.monad.map f z) = mapObs (arrow f) (read z) := by
  cases z with
  | inl x => exact (Seg.Obs.map_ret (Res.mk ∅ (x, ())) (mapExit (arrow f))).symm
  | inr u =>
    apply congrArg (fun ex => Seg.Obs.mk ex (∅ : Set (Res A Unit)) True)
    ext
    simp [Partiality.read]

theorem partial_bound (z : (partiality A).obj.monad.obj X) : Bounded Unit (read z).ex := by
  cases z with
  | inl x => exact ⟨fun _ => some (1, Res.mk ∅ (x, ())), fun _ h => ⟨(), congrArg some h.symm⟩⟩
  | inr _ => exact ⟨fun _ => none, fun _ h => h.elim⟩

end Proofs
end Silmaril.SSA.NominalResumptions
