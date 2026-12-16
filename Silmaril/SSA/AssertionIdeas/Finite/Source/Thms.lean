module

public import Silmaril.SSA.AssertionIdeas.Finite.Source.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Finite.Source.Thms

/-! # Correctness of the executable finite-state check on λ_lab -/

public section
namespace Silmaril.SSA.AssertionIdeas.Finite

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Finite
open Silmaril.SSA.AssertionPowerset _root_.SSA

variable {H : Type} {S : Sig} (M : Machine H S) {Γ : Ctx S} {A : S.Ty}

variable [Fintype H] {ε : Eff} {L : S.LTy} {K : S.CTy}

theorem query_correct (a : Tm S ε Γ A) (γ : M.impl.ctx Γ) :
    Computes (M.query a γ) (M.impl.interp a γ) :=
  Proofs.SSA.AssertionIdeas.Finite.query_correct M a γ

/-- The stoup is the return type of D. By `Interp.interp_D` this
is the original label or region interpretation. -/
theorem compare_iff [DecidableEq H] [DecidableEq (M.impl.lty L)] (r t : LTm S Γ L K)
    (p : M.impl.ctx (K.ext Γ) → H → Bool) (q : M.impl.ctx (K.ext Γ) → M.impl.lty L × H → Bool) :
    M.compare r t p q = true ↔ ∀ γ, Equation {h | p γ h = true}
      (M.impl.interp r.D γ) (M.impl.interp t.D γ) (fun y => {h | q γ (y, h) = true}) :=
  Proofs.SSA.AssertionIdeas.Finite.compare_iff M r t p q

/-- Untyped equivalence of every region and label in the given
finite interpretation, including equally faulting terms. -/
theorem equates_iff [DecidableEq H] [DecidableEq (M.impl.lty L)] (r t : LTm S Γ L K) :
    M.equates r t = true ↔ M.impl.interpL r = M.impl.interpL t :=
  Proofs.SSA.AssertionIdeas.Finite.equates_iff M r t

end Silmaril.SSA.AssertionIdeas.Finite
