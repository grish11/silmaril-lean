module

public import Silmaril.SSA.AllocationFreshness.Defs

/-! # The allocation invariant for Neel Krishnaswami’s sequential judgements -/

@[expose] public section

namespace SSA.AllocationFreshness

open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {E : EffAlg (model N)}

/-- Every region endpoint satisfies the exception bound. An equation
must satisfy it on both sides, independently of the intermediate syntax. -/
def Invariant : Judg (model N) E → Prop
  | .reg _ L t P _ => Bounded L t P
  | .eqReg L t u P => Bounded L t P ∧ Bounded L u P
  | .lab .. | .eqLab .. => True

/-- The check on an optional equation table, before adding a frame.
Substitution is part of the pinned instance rule. -/
def BoundedEntries (sg : Specs (model N)) : Prop :=
  ∀ {Γ Δ : Ctx sig} {l : sig.LTy} (L : LTyR (model N) Γ l)
    (t u : RTm (model N) Γ l .reg) (P : Assn (model N) Γ),
    sg.ax L t u P → ∀ σ : Subst Γ Δ,
      Bounded (L.substS σ) (t.subst σ) (P.substS σ) ∧
      Bounded (L.substS σ) (u.subst σ) (P.substS σ)

end SSA.AllocationFreshness
