module

public import Silmaril.SSA.HeapLocal.Complete.Defs
import Silmaril.Proofs.SSA.HeapLocal.Complete

/-!
# The partial local heap monad is complete Elgot

New answer to the iteration question in Neel Krishnaswami's
`notes/heap-monad.md` §6. The guard allows every loop.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA HeapSlice CategoryTheory Calco2019
variable (A : Type) [DecidableEq A] [Infinite A]

theorem dagger_fix {H : Type} [NomSepAlg A H] [Store A H]
    {X Y : KleisliObj A true H} (f : X ⟶ (kSums A H).sum Y X) :
    f ≫ (kSums A H).desc (𝟙 Y) (dagger f) = dagger f := Proofs.dagger_fix f

section

variable (H : Type := Heap A) [NomSepAlg A H] [Store A H]

noncomputable def fixpoints : (Guardedness.greatest (kSums A H)).Fixpoints where
  iterate f _ := dagger f
  fixpoint f _ := dagger_fix A f

theorem naturalCodiagonal : (fixpoints A H).NaturalCodiagonal where
  naturality f g _ _ := Proofs.dagger_natural f g
  codiagonal f _ _ _ _ := Proofs.dagger_codiagonal f

theorem uniformity : (fixpoints A H).Uniform (Kleisli.Adjunction.toKleisli (monadOver A H true)) :=
  fun f g u _ _ h => Proofs.dagger_uniform f g u h

/-- The library derives dinaturality from the other laws for total guardedness. -/
noncomputable def completeElgot : GuardedElgotMonad (sums A H) where
  monad := monadOver A H true
  guard := .greatest _
  iteration := ⟨fixpoints A H, naturalCodiagonal A H,
    dinaturality_of_uniform (fixpoints A H) (naturalCodiagonal A H) (uniformity A H)⟩
  uniformity := uniformity A H

theorem completeElgot_total : (completeElgot A H).IsElgot := fun _ => trivial

end

variable {H : Type} [NomSepAlg A H] [Store A H]

theorem completeElgot_iter {X Y : KleisliObj A true H} (f : X ⟶ (kSums A H).sum Y X) :
    arrow ((completeElgot A H).iteration.iterate f trivial) = iter (arrow f) := rfl

end Silmaril.SSA.HeapLocal
