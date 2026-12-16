module

public import Silmaril.SSA.IndexedParallel.Lower.Expansion
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Presentation

/-! # Presentation of the two native lower-tier observation institutions -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope Semantics
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Control)
open Parallel.Institution (Model lowerControl observation)
open Silmaril.Logic.Institution (Room CoIns)
open IndexedProducts (Profile)

universe u v w

variable {τ ε : Type u} {ν : Type w} [DecidableEq ν]

section Common

variable [HasProduct τ] [HasUnit τ] {t : Tier} [CaseTypes t τ] (ht : t ≠ .iter)
  {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A : τ} {p : Profile}

/-- Native observation fixes the free context. Only the bound context, result type
and the two exact endpoints vary within a room. -/
structure Equation (p : Profile) (P : InstrSig τ ε) (Γ : Ctx ν τ) where
  n : Nat
  β : BoundCtx τ n
  A : τ
  lhs : (Term.split ht p P Γ β A).Classes
  rhs : (Term.split ht p P Γ β A).Classes

def Expr.equate (a b : Expr t P Γ β A) : Parallel.Institution.Equation P t Γ :=
  ⟨n, β, A, a.term, b.term, a.typing, b.typing⟩

def Term.equate (a b : Term t p P Γ β A) : Equation ht p P Γ :=
  ⟨n, β, A, (Term.split ht p P Γ β A).classOf a, (Term.split ht p P Γ β A).classOf b⟩

/-- Sentences have an inverse translation, even when typing evidence is non-unique. -/
def sentences (Γ : Ctx ν τ) (p : Profile) (P : InstrSig τ ε) :
    Equation ht p P Γ ≃ Parallel.Institution.Equation P t Γ where
  toFun s := Expr.equate ((Term.split ht p P Γ _ _).equiv s.lhs) ((Term.split ht p P Γ _ _).equiv s.rhs)
  invFun s := Term.equate ht (Term.quote ht p ⟨_, s.lhs⟩) (Term.quote ht p ⟨_, s.rhs⟩)
  left_inv s := congrArg₂ (Equation.mk s.n s.β s.A)
    ((Term.split ht p P Γ _ _).equiv.symm_apply_apply s.lhs)
    ((Term.split ht p P Γ _ _).equiv.symm_apply_apply s.rhs)
  right_inv s := congrArg₂ Expr.equate
    (Term.expand_quote ht p ⟨_, s.lhs⟩) (Term.expand_quote ht p ⟨_, s.rhs⟩)

theorem sentences_map (σ : P ⟶ Q) (a b : Term t p P Γ β A) :
    sentences ht Γ p Q ((a.map σ).equate ht (b.map σ)) =
      (sentences ht Γ p P (a.equate ht b)).map σ :=
  congrArg₂ Expr.equate (Term.expand_map σ a) (Term.expand_map σ b)

variable {D : τ → Type v} [ProductModel D] [UnitModel D] (C : Control t D Id)

/-- Normalized signature objects, with the full native model category in each room. -/
def institution (Γ : Ctx ν τ) (p : Profile) :
    InstrSig τ ε ⥤ Room.{max u w, v + 1, max u (v + 1)} :=
  IndexedLambdaSSA.Institution.present (observation ht C Γ) (sentences ht Γ p)

def toNative (Γ : Ctx ν τ) (p : Profile) :
    institution (ε := ε) ht C Γ p ≅ observation ht C Γ :=
  IndexedLambdaSSA.Institution.toBinary (observation ht C Γ) (sentences ht Γ p)

def coInsIso (Γ : Ctx ν τ) (p : Profile) :
    (show CoIns from ⟨InstrSig τ ε, institution ht C Γ p⟩) ≅
      (show CoIns from ⟨InstrSig τ ε, observation ht C Γ⟩) :=
  IndexedProducts.coInsIso (toNative ht C Γ p)

def compare (Γ : Ctx ν τ) (p q : Profile) :
    institution (ε := ε) ht C Γ p ≅ institution ht C Γ q :=
  toNative ht C Γ p ≪≫ (toNative ht C Γ q).symm

theorem compare_trans (Γ : Ctx ν τ) (p q r : Profile) :
    compare (ε := ε) ht C Γ p q ≪≫ compare ht C Γ q r = compare ht C Γ p r := by
  ext1
  simp [compare]

/-- The sentence action is structural relabelling on representatives. -/
theorem map_equate (σ : P ⟶ Q) (a b : Term t p P Γ β A) :
    ((institution ht C Γ p).map σ).sen (a.equate ht b) = (a.map σ).equate ht (b.map σ) :=
  (sentences ht Γ p Q).injective
    ((IndexedLambdaSSA.Institution.map_expand (observation ht C Γ) (sentences ht Γ p) σ _).trans
      (sentences_map ht σ a b).symm)

/-- The whole reduct functor is unchanged, including its action on strict arrows. -/
theorem reduct (σ : P ⟶ Q) :
    ((institution ht C Γ p).map σ).mod = Model.reductFunctor (D := D) σ := rfl

/-- A native computation can be compared at every environment. -/
def Expr.eval (M : Model D P) (e : Expr t P Γ β A) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    M.M (D A) :=
  e.typing.denote D M.instr M.par (lowerControl ht C M.M) γ ρ

theorem sat_expand (M : Model D P) (a b : Term t p P Γ β A) :
    ((institution ht C Γ p).obj P).Sat M (a.equate ht b) ↔
      ∀ (γ : FreeEnv D Γ) (ρ : BoundEnv D β),
        a.expand.eval ht C M γ ρ = b.expand.eval ht C M γ ρ := Iff.rfl

theorem expand_reduct (σ : P ⟶ Q) (M : Model D Q) (a : Term t p P Γ β A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (a.map σ).expand.eval ht C M γ ρ = a.expand.eval ht C (M.reduct σ) γ ρ := by
  rw [Term.expand_map]
  exact Parallel.Institution.denote_mapInstr _ _ _ σ _ γ ρ

theorem expand_hom {M N : Model D P} (f : M ⟶ N) (a : Term t p P Γ β A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    f.app (a.expand.eval ht C M γ ρ) = a.expand.eval ht C N γ ρ :=
  Parallel.Institution.denote_hom f ht C _ γ ρ

end Common

variable (Γ : Ctx ν τ) (D : τ → Type v) (p : Profile)

section LetPar

variable [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D]

abbrev letParInstitution := institution (ε := ε) (by decide) (Control.seq D Id) Γ p

/-- No coproduct, bottom effect, subtyping, symmetric pairing or iteration required. -/
def letParIso : letParInstitution (ε := ε) Γ D p ≅ LetPar.observation Γ D :=
  toNative (by decide) (Control.seq D Id) Γ p

end LetPar

section LetParCase

variable [TypeFormers τ] [ProductModel D] [UnitModel D] [CoproductModel D] [EmptyModel D]

abbrev letParCaseInstitution := institution (ε := ε) (by decide) (Control.case D Id) Γ p

/-- The only additional capabilities are the value interpretations of sums and zero. -/
def letParCaseIso : letParCaseInstitution (ε := ε) Γ D p ≅ LetParCase.observation Γ D :=
  toNative (by decide) (Control.case D Id) Γ p

end LetParCase
end Silmaril.SSA.IndexedParallel.Lower
