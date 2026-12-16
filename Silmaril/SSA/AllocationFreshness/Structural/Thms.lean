module

public import Silmaril.SSA.AllocationFreshness.Defs
import Silmaril.Proofs.SSA.AllocationFreshness.Structural

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

variable {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {t u : RTm (model N) Γ l .reg}

/-- Strengthen the input and widen the set of admitted post-heaps. -/
theorem mono (h : Bounded L t P) (sub : Q.Entails P)
    (post : ∀ γ a, L.at γ a ⊆ K.at γ a) : Bounded K t Q :=
  Proofs.mono h sub post

/-- A finite alternative takes the larger of the two bounds. -/
theorem union (hp : Bounded L t P) (hq : Bounded L t Q) :
    Bounded L t (P.or Q) :=
  Proofs.union hp hq

/-- Separating off a frame preserves the bound, even when the frame
itself has arbitrarily large support. -/
theorem frame (h : Bounded L t P) (F : Assn (model N) Γ) :
    Bounded (L.star F) t (P.star F) :=
  Proofs.frame h F

/-- Existential elimination can change the exceptional names but
retains a uniform bound on their number. -/
theorem hide {A : sig.Ty} {R : Assn (model N) (A :: Γ)}
    (h : Bounded L.wk t.wk R) : Bounded L t R.ex :=
  Proofs.hide h

end SSA.AllocationFreshness
