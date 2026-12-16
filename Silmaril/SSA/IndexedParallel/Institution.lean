module

public import Silmaril.SSA.IndexedParallel.Eval

public import Silmaril.SSA.IndexedParallel.Expansion
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Presentation
import Silmaril.Proofs.SSA.IndexedParallel.Eval

/-! # Exact equations, direct satisfaction and natural isomorphism of LetParIter institutions -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open Silmaril.Logic.Institution (Room CoIns)
variable {p : Profile}

/-- Both endpoints are checked at one judgment. The quotient identifies
only identical binary expansions, down to the intermediate typing indices. -/
structure Equation (p : Profile) (P : InstrSig τ ε) (ν : Type w) [DecidableEq ν] where
  Γ : Ctx ν τ
  n : Nat
  β : BoundCtx τ n
  A : τ
  lhs : (Term.split p P Γ β A).Classes
  rhs : (Term.split p P Γ β A).Classes

def Term.equate (a b : Term p P Γ β A) : Equation p P ν :=
  ⟨Γ, n, β, A, (Term.split p P Γ β A).classOf a, (Term.split p P Γ β A).classOf b⟩

/-- Local sentences have exactly the native free context, bound scope and result type. -/
def sentences (ν : Type w) [DecidableEq ν] (p : Profile) (P : InstrSig τ ε) :
    Equation p P ν ≃ Sentence P ν where
  toFun s := ⟨s.Γ, s.n, s.β, s.A, (Term.split p P _ _ _).equiv s.lhs, (Term.split p P _ _ _).equiv s.rhs⟩
  invFun s := (Term.quote p s.lhs).equate (Term.quote p s.rhs)
  left_inv s := congrArg₂ (Equation.mk s.Γ s.n s.β s.A)
    ((Term.split p P _ _ _).equiv.symm_apply_apply s.lhs)
    ((Term.split p P _ _ _).equiv.symm_apply_apply s.rhs)
  right_inv s := congrArg₂ (Sentence.mk s.Γ s.n s.β s.A)
    (Term.expand_quote p s.lhs) (Term.expand_quote p s.rhs)

theorem sentences_map (σ : P ⟶ Q) (a b : Term p P Γ β A) :
    sentences ν p Q ((a.map σ).equate (b.map σ)) = (sentences ν p P (a.equate b)).map σ :=
  congrArg₂ (Sentence.mk Γ n β A) (Term.expand_map σ a) (Term.expand_map σ b)

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

theorem Term.eval_expand (M : Model P) (a : Term p P Γ β A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    a.eval M γ ρ = M.eval a.expand γ ρ :=
  Proofs.eval_expand M a γ ρ

theorem Term.eval_reduct (σ : P ⟶ Q) (M : Model Q) (a : Term p P Γ β A)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (a.map σ).eval M γ ρ = a.eval (M.reduct σ) γ ρ := by
  rw [Term.eval_expand, Term.expand_map, Model.eval_reduct, Term.eval_expand]

theorem Term.eval_hom {M N : Model P} (f : M ⟶ N) (a : Term p P Γ β A)
    (γ : CtxDen Γ) (ρ : BoundDen β) : f.app (a.eval M γ ρ) = a.eval N γ ρ := by
  rw [Term.eval_expand, Term.eval_expand]
  exact Model.Hom.eval f _ γ ρ

def institution (ν : Type w) [DecidableEq ν] (p : Profile) :
    InstrSig τ ε ⥤ Room.{max u w, v + 1, max u (v + 1)} :=
  IndexedLambdaSSA.Institution.present (inst ν) (sentences ν p)

def toNative (ν : Type w) [DecidableEq ν] (p : Profile) :
    institution (τ := τ) (ε := ε) ν p ≅ inst ν :=
  IndexedLambdaSSA.Institution.toBinary (inst ν) (sentences ν p)

/-- An isomorphism in coINS over the native primitive signatures. -/
def coInsIso (ν : Type w) [DecidableEq ν] (p : Profile) :
    (show CoIns from ⟨InstrSig τ ε, institution ν p⟩) ≅ (show CoIns from ⟨InstrSig τ ε, inst ν⟩) :=
  IndexedProducts.coInsIso (toNative ν p)

def compare (ν : Type w) [DecidableEq ν] (p q : Profile) :
    institution (τ := τ) (ε := ε) ν p ≅ institution ν q :=
  toNative ν p ≪≫ (toNative ν q).symm

theorem compare_trans (p q r : Profile) :
    compare (τ := τ) (ε := ε) ν p q ≪≫ compare ν q r = compare ν p r := by
  ext1
  simp [compare]

/-- The conjugated signature action is structural relabelling on representatives. -/
theorem map_equate (σ : P ⟶ Q) (a b : Term p P Γ β A) :
    ((institution ν p).map σ).sen (a.equate b) = (a.map σ).equate (b.map σ) :=
  (sentences ν p Q).injective
    ((IndexedLambdaSSA.Institution.map_expand (inst ν) (sentences ν p) σ _).trans
      (sentences_map σ a b).symm)

/-- Equality of the whole reduct functor, including its action on strict arrows. -/
theorem reduct (σ : P ⟶ Q) : ((institution ν p).map σ).mod = reductFunctor σ := rfl

theorem sat_equate (M : Model P) (a b : Term p P Γ β A) :
    ((institution ν p).obj P).Sat M (a.equate b) ↔
      ∀ (γ : CtxDen Γ) (ρ : BoundDen β), a.eval M γ ρ = b.eval M γ ρ := by
  simp only [Term.eval_expand]
  rfl

/-- Validate an indexed source against a native candidate in every model
using a generated equation, even if the expansions are different. -/
theorem validate (M : Model P) (a : Term p P Γ β A) (b : Expr P Γ β A)
    (h : Related (⊥ : ε) a.expand b) (γ : CtxDen Γ) (ρ : BoundDen β) :
    a.eval M γ ρ = M.eval b γ ρ :=
  (a.eval_expand M γ ρ).trans (satisfaction_of_equiv M ⟨Γ, n, β, A, a.expand, b⟩ h γ ρ)

end Silmaril.SSA.IndexedParallel
