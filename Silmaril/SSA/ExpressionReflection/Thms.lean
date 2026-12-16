module

public import Silmaril.SSA.ExpressionReflection.Consistency.Thms
public import Silmaril.SSA.ExpressionReflection.Separation.Thms

/-!
# Standalone expression conservativity

**Neel Krishnaswami**, *ssa-v2*, `notes/ssa.md` §§2.1, 2.7 and §5 point 3,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These new proofs concern Figures 14–16 of Ghalayini and Krishnaswami's
*The Denotational Semantics of SSA* under the two-effect restriction.
-/

public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ : Ctx S} {A : S.Ty} {F : Fragment}
  {a b : Tm S .imp Γ A} {v w : Tm S .pure Γ A}

/-- Restrict an arbitrary λ_iter equation to the fragment of its endpoints. -/
theorem reflect (ha : F.fits a) (hb : F.fits b) (h : Eqv a b) : ExprEq F a b := by
  by_cases e : F = .iter
  · subst F; exact ExprEq.of_iter h
  · exact complete e ha hb (fun M => M.interp.sound h)

/-- Exact characterization, including the endpoint checks. -/
theorem fragment_iff : ExprEq F a b ↔ F.fits a ∧ F.fits b ∧ Eqv a b :=
  ⟨fun h => ⟨h.endpoints.1, h.endpoints.2, h.sound⟩, fun h => reflect h.1 h.2.1 h.2.2⟩

/-- Iteration adds no standalone equations between loop-free computations. -/
theorem paper_iff (ha : Fragment.paper.fits a) (hb : Fragment.paper.fits b) :
    ExprEq .paper a b ↔ Eqv a b :=
  ⟨ExprEq.sound, reflect ha hb⟩

/-- On pure endpoints neither effects nor iteration add equations.
The signature and the input and result types are arbitrary. -/
theorem value_iff : ValueEq v w ↔ Eqv v.up w.up :=
  ⟨ExprEq.sound, reflect (Fragment.fits_up _ v) (Fragment.fits_up _ w)⟩

/-- Equivalently, translate using Krishnaswami's λ_lab return continuation. -/
theorem lab_iff (ha : F.fits a) (hb : F.fits b) :
    ExprEq F a b ↔
      LEqv (a.C (.app (.stoup (L := .arr A)) (.var .z))) (b.C (.app .stoup (.var .z))) :=
  (Iff.intro ExprEq.sound (reflect ha hb)).trans Eqv.iff_C

/-- The action-tree models alone characterize derivability at either
loop-free bound. This makes no completeness claim for looping endpoints. -/
theorem models_iff (hn : F ≠ .iter) (ha : F.fits a) (hb : F.fits b) :
    ExprEq F a b ↔ ∀ M : Model S, M.interp.interp a = M.interp.interp b :=
  ⟨fun e M => M.interp.sound e.sound, complete hn ha hb⟩

end SSA.ExpressionReflection
