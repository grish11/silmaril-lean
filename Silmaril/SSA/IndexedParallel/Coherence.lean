module

public import Silmaril.SSA.IndexedParallel.Semantics

public import Silmaril.Semantics.Elgot.Parallel.Thms
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

import Silmaril.Proofs.SSA.IndexedParallel.Coherence

/-! # Flat, reindexed and grouped parallel computations -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open IndexedProducts (Tuple)
open Elgot (ParallelPairing)

universe v
variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
variable {k l : Nat} (F : ParallelPairing m)

theorem fork_reindex (Y : Fin k → Type v) (p : Fin l ≃ Fin k) (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => fun i => x (p i)) <$> fork F Y a =
      fork F (Y ∘ p) (fun i => a (p i)) :=
  Proofs.fork_reindex F Y p a

theorem fork_group (Y : Fin k → Type v) (d : Fin l → Nat) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => fun i j => x (p ⟨i, j⟩)) <$> fork F Y a =
      fork F (fun i => (j : Fin (d i)) → Y (p ⟨i, j⟩))
        (fun i => fork F (fun j => Y (p ⟨i, j⟩)) (fun j => a (p ⟨i, j⟩))) :=
  Proofs.fork_group F Y d p a

theorem fork_natural (Y Z : Fin k → Type v) (f : ∀ i, Y i → Z i) (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => fun i => f i (x i)) <$> fork F Y a =
      fork F Z (fun i => f i <$> a i) :=
  Proofs.fork_natural F Y Z f a

open Silmaril.Isotope LetIter.ProofRelevant.Semantics
universe u
variable {τ : Type u} [TypeFormers τ] [Subtyping τ] [TypeModel.{u,v} τ]

abbrev block (X : Fin k → τ) {d : Fin l → Nat} (p : (Σ i, Fin (d i)) ≃ Fin k) (i : Fin l)
    (j : Fin (d i)) := X (p ⟨i, j⟩)

/-- The outer field is a native product for each block, including empty blocks. -/
def regroup (X : Fin k → τ) {d : Fin l → Nat} (p : (Σ i, Fin (d i)) ≃ Fin k) :
    TyDen (result X) ≃ TyDen (result (fun i => result (block X p i))) :=
  (fields X).trans ((Equiv.piCongrLeft (fun i => TyDen (X i)) p).symm.trans
    ((Equiv.piCurry (fun i j => TyDen (block X p i j))).trans
      ((Equiv.piCongrRight (fun i => (fields (block X p i)).symm)).trans (fields _).symm)))

end Silmaril.SSA.IndexedParallel
