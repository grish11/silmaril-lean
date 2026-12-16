module

public import Silmaril.SSA.LexicalComparison.Loops.Defs
import Silmaril.Proofs.SSA.LexicalComparison.Loops

/-! Structured lowering and the local Böhm–Jacopini claim of `notes/ssa.md` §2.4. -/

public section

namespace SSA.LexicalComparison

open LexEquations

variable {S : Sig} {Γ L : Ctx S}

/-- The stoup binder shares a record without a purity condition on it. -/
theorem sharedCat_eqv (N : Ctx S) (f : Lbl S Γ (lty L) (lty N)) :
    LEqv (sharedCat N f) (LTm.cat N .stoup f) :=
  Proofs.sharedCat_eqv N f

/-- The structured term and Krishnaswami's composite translation are
provably equal in λ_iter, even with expression loops. -/
theorem lower_eqv (r : Rgn S Γ L) : Eqv r.tr.D (lower r) :=
  Proofs.lower_eqv r

/-- Lowering preserves and reflects inherited equality. -/
theorem inherited_iff_lower {r s : Rgn S Γ L} :
    Rgn.Eqv r s ↔ Eqv (lower r) (lower s) :=
  LEqv.iff_D_reg.trans
    ⟨fun h => (lower_eqv r).symm.trans (h.trans (lower_eqv s)),
     fun h => (lower_eqv r).trans (h.trans (lower_eqv s).symm)⟩

/-- The lexical expression fragment of §2.1 consists exactly of the terms
with no iterations, at either intrinsic effect. -/
theorem paper_iff_no_iter {ε : Eff} {A : S.Ty} (a : Tm S ε Γ A) (d : Nat) :
    Fragment.paper.fits a ↔ iterDepths a d = [] :=
  Proofs.paper_iff_no_iter a d

/-- One new loop, with each supplied block nested once inside it. -/
theorem depths_runGroup (N L : Ctx S)
    (w : ∀ ⦃B : S.Ty⦄, Var N B → Tm S .imp (B :: Γ) (lty (N ++ L)).erase) (d : Nat) :
    iterDepths (runGroup N L w) d = d :: blockDepths N (fun _ x => iterDepths (w x) (d + 1)) :=
  Proofs.depths_runGroup N L w d

/-- On paper regions the depth lists match exactly, hence so do their
lengths. This counts syntactic loops including unreachable ones. -/
theorem lower_depths (r : Rgn S Γ L) (h : IsPaper r) (d : Nat) :
    iterDepths (lower r) d = whereDepths r d :=
  Proofs.lower_depths r h d

end SSA.LexicalComparison
