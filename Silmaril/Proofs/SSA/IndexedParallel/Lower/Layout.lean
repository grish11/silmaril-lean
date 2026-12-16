module

public import Silmaril.SSA.IndexedParallel.Lower.Layout

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower.Proofs

open Silmaril.Isotope Semantics

universe u v

variable {τ : Type u} [HasProduct τ] [HasUnit τ] {k l : Nat} {d : Fin l → Nat}
  (D : τ → Type v) [ProductModel D] [UnitModel D]
  {m : Type v → Type v} [Monad m] [LawfulMonad m] (F : Elgot.ParallelPairing m)

set_option backward.isDefEq.respectTransparency false in
theorem fork_fields (X : Fin k → τ) (a : ∀ i, m (D (X i))) :
    fields D X <$> fork D F.pair X a = IndexedParallel.fork F (fun i => D (X i)) a := by
  induction k using Nat.twoStepInduction with
  | zero => exact map_pure _ _
  | one => rfl
  | more k _ ih =>
    let T := Fin.tail X
    let tail := fork D F.pair T (Fin.tail a)
    let split := ProductModel.productEquiv (D := D) (X 0) (result T)
    let join := Fin.consEquiv (fun i => D (X i))
    change fields D X <$> (F.pair (a 0) tail >>= fun x => pure (split.symm x)) =
      join <$> F.pair (a 0) (IndexedParallel.fork F (fun i => D (T i)) (Fin.tail a))
    rw [bind_pure_comp, ← ih T]
    have h := F.natural id (fields D T) (a 0) tail
    rw [id_map] at h
    rw [← h, Functor.map_map, Functor.map_map]
    congr 1
    funext v
    change join (Prod.map id (fields D T) (split (split.symm v))) = _
    rw [split.apply_symm_apply]

private theorem fork_pack (X : Fin k → τ) (a : ∀ i, m (D (X i))) :
    fork D F.pair X a = (fields D X).symm <$> IndexedParallel.fork F (fun i => D (X i)) a := by
  rw [← fork_fields, Functor.map_map]
  simp only [Equiv.symm_apply_apply]
  exact (id_map _).symm

theorem fork_permute (X : Fin k → τ) (p : Fin l ≃ Fin k) (a : ∀ i, m (D (X i))) :
    permute D X p <$> fork D F.pair X a = fork D F.pair (X ∘ p) (fun i => a (p i)) := by
  let Y i := D (X i)
  rw [fork_pack D F (X ∘ p)]
  change _ = (fields D (X ∘ p)).symm <$> IndexedParallel.fork F (Y ∘ p) (fun i => a (p i))
  rw [← IndexedParallel.fork_reindex, ← fork_fields D F X, Functor.map_map, Functor.map_map]
  rfl

theorem fork_regroup (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k) (a : ∀ i, m (D (X i))) :
    regroup D X p <$> fork D F.pair X a =
      fork D F.pair (fun i => result (block X p i))
        (fun i => fork D F.pair (block X p i) (fun j => a (p ⟨i, j⟩))) := by
  let Y i := D (X i)
  let R i := result (block X p i)
  let pack i := (fields D (block X p i)).symm
  let inner i := IndexedParallel.fork F (fun j => Y (p ⟨i, j⟩)) (fun j => a (p ⟨i, j⟩))
  rw [fork_pack D F R]
  have h (i : Fin l) : fork D F.pair (block X p i) (fun j => a (p ⟨i, j⟩)) = pack i <$> inner i :=
    fork_pack D F _ _
  simp only [h]
  rw [← IndexedParallel.fork_natural F (fun i => Values D (block X p i)) (fun i => D (R i))
    (fun i => pack i) inner, ← IndexedParallel.fork_group F Y d p a, ← fork_fields D F X]
  simp only [Functor.map_map]
  rfl

end Silmaril.SSA.IndexedParallel.Lower.Proofs
