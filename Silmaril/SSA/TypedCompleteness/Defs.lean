module

public import Silmaril.SSA.FootprintCompleteness.Dispatch.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Thms

/-!
# The typed fragment of Neel Krishnaswami's C2

New formulations for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA` for attribution and the source revision.
-/

@[expose] public section

namespace SSA.TypedCompleteness

open Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Both endpoints must have actual partial derivations at the given
precondition and refined stoup. Their region effects may differ. -/
def CompleteAt (L : LTyR (model N) Γ l) (P : Assn (model N) Γ) : Prop :=
  ∀ (r s : Reg sig Γ l) (ε δ : Fx), heapStraight r → heapStraight s →
    Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε) →
    Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ) →
    EqReg L (realize (model N) r) (realize (model N) s) P →
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P)

/-- Typed C2 with the pinned sequential rules and standard heap predicates. -/
def TypedC2 (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ l} (L : LTyR (model N) Γ l) (P : Assn (model N) Γ), CompleteAt L P

/-- One arrow, with the identity exit effect. Internal labels are unrestricted. -/
def SingleExit (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ A} (U : Assn (model N) (A :: Γ)) (P : Assn (model N) Γ),
    CompleteAt (.arr A U .one) P

/-- Encode the exit index and its payload as a single tagged value.
The real program is left intact under a stoup let. -/
def encode (r : Reg sig Γ l) : Reg sig Γ (.arr l.erase) :=
  .slet (LTm.unpack l .stoup) r

/-- Use the pinned dispatch term to restore the original exits. -/
def decode (l : sig.LTy) (r : Reg sig Γ (.arr l.erase)) : Reg sig Γ l :=
  .slet (LTm.pack l .stoup) r

/-- Retain each exit assertion at its own tag. -/
noncomputable def tagged (L : LTyR (model N) Γ l) : LTyR (model N) Γ (.arr l.erase) :=
  .arr l.erase (packed L) .one

end SSA.TypedCompleteness
