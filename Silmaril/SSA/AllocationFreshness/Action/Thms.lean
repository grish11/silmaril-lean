module

public import Silmaril.SSA.AllocationFreshness.Support.Thms
public import Silmaril.SSA.AllocationFreshness.Step.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Action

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

/-- Even the stronger fresh action premise has the exception bound for
a standard allocation. Other action heads impose no condition. -/
theorem action {sg : Specs (model N)} (hs : sg.sp .alloc = allocSpec) {f : SEOp}
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (sg.sp f).G)
    (r : RTm (model N) (sig.etrg f :: Γ) l .reg) (F : Assn (model N) Γ)
    (ht : TypReg L.wk r ((((sg.sp f).postAt v e).star F.wk).and Assn.fresh)) :
    Bounded L (.op f v r) (((sg.sp f).preAt v e).star F) :=
  Proofs.action hs v e r F ht

/-- A read-only invariant rule cannot bypass the bound. A leading
allocation followed by a return would grow every admissible heap. -/
theorem read_only {m : Mode} {ε : Fx} (ht : ValidReg m L t P ε) (hr : ε.ro)
    (F' F : Assn (model N) Γ) (δ : Fx) :
    Bounded (((L.and F').star F).seq δ) t ((P.and F').star F) :=
  Proofs.read_only ht hr F' F δ

end SSA.AllocationFreshness
