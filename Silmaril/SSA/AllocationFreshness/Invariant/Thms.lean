module

public import Silmaril.SSA.AllocationFreshness.Invariant.Defs
public import Silmaril.SSA.AllocationFreshness.Structural.Thms
public import Silmaril.SSA.AllocationFreshness.Action.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Invariant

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

/-- The full derivation system preserves the bound. Signature-specific
entries are the only equations checked separately. -/
theorem invariant {sg : Specs (model N)} {E : EffAlg (model N)}
    (hs : sg.sp .alloc = allocSpec) (hv : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (ha : ∀ {Γ : Ctx sig} {l : sig.LTy} (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l .reg)
      (P : Assn (model N) Γ), sg.ax L t u P → EqReg L t u P)
    (hb : BoundedEntries sg) {j : Judg (model N) E} (h : Der sg E j) : Invariant j :=
  Proofs.invariant hs hv ha hb h

/-- All original derivations, for any sequential effect algebra. -/
theorem original {E : EffAlg (model N)} {j : Judg (model N) E}
    (h : Der (specs N) E j) : Invariant j :=
  Proofs.original h

end SSA.AllocationFreshness
