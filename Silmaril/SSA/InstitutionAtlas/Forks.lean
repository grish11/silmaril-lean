module

public import Silmaril.SSA.IndexedParallel.Institution
public import Silmaril.SSA.IndexedParallel.Semantics

/-!
# Replacing the continuation of a parallel computation

Use the native LetParIter institution. The fields run under the
model's chosen pairing. None of the fields has to be pure.
-/

public section

namespace Silmaril.SSA.InstitutionAtlas.Forks

open CategoryTheory Silmaril.Isotope Silmaril.SSA.IndexedParallel
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open LetIter.ProofRelevant.Semantics

universe u v w

variable {τ ε : Type u} [TypeFormers τ] [Subtyping τ] [TypeModel.{u,v} τ] [Bot ε]
    {ν : Type w} [DecidableEq ν] {P Q : InstrSig τ ε}
    {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {B : τ}
    (X : Fin k → τ) (fields : Branches P Γ β X) (a b : Expr P Γ (scope β X).2 B)

/-- It suffices to validate a replacement on every input extended by
the ordered result slots. The fork is identical on the two sides. -/
theorem replace (M : Model P)
    (check : ((inst ν).obj P).Sat M ⟨Γ, (scope β X).1, (scope β X).2, B, a, b⟩) :
    ((inst ν).obj P).Sat M ⟨Γ, n, β, B, letPar X fields a, letPar X fields b⟩ := by
  intro γ ρ
  erw [eval_letPar, eval_letPar]
  exact congrArg _ (funext fun x => check γ (frame β X (ρ, x)))

/-- Translate an optimization justified under assumptions into a target
signature, carrying every assumption along the same map. -/
theorem link (f : P ⟶ Q) (premises : Set (Sentence P ν))
    (check : ((inst ν).obj P).Entails premises ⟨Γ, (scope β X).1, (scope β X).2, B, a, b⟩) :
    ((inst ν).obj Q).Entails (((inst ν).map f).sen '' premises)
      (((inst ν).map f).sen ⟨Γ, n, β, B, letPar X fields a, letPar X fields b⟩) :=
  ((inst ν).map f).entails_map (fun M h => replace X fields a b M (check M h))

/-- The same certificate works with indexed spelling throughout,
including in the branches and under the continuation binders. -/
theorem indexed {p : IndexedProducts.Profile} (f : IndexedProducts.Spelling p k)
    (e : ∀ i, Term p P Γ β (X i)) (t r : Term p P Γ (scope β X).2 B)
    (M : Model P) (h : ((institution ν p).obj P).Sat M (t.equate r)) :
    ((institution ν p).obj P).Sat M ((Term.bindPar f X e t).equate (Term.bindPar f X e r)) := by
  rw [sat_equate] at h ⊢
  simp only [Term.eval_expand, Term.expand] at h ⊢
  exact replace X (fun i => (e i).expand) t.expand r.expand M h

end Silmaril.SSA.InstitutionAtlas.Forks
