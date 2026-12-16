module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Expansion
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Selected

/-! # Indexed LetCase with exact operation algebras and relational models -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Case

open Silmaril.Isotope CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Relational.LetCase (Program Sentence)
open LetCase.LocallyNameless Theory Semantics
open IndexedProducts (Split)

universe u v
variable {τ ε ν : Type u} [DecidableEq ν] [TypeFormers τ]
  (p : Profile) (Γ : Ctx ν τ) (P : InstrSig τ ε) (i : TypingIndex τ)

def rawSplit (p : Profile) (ν Φ : Type*) (n : Nat) :
    Split (Term p ν Φ n) (Tm ν Φ n) :=
  ⟨Term.lower, quote p, lower_quote p⟩

/-- Checking is extrinsic at the expanded judgment. The derivation is data. -/
abbrev Side := Selected (rawSplit p ν P.Instr i.depth) (fun a : Program P Γ i => a.1)

def split : Split (Side p Γ P i) (Program P Γ i) :=
  Selected.split _ _

def equations : Tiers.Equation (split p Γ P) ≃ Sentence P Γ :=
  Tiers.equations (split p Γ P)

def algebra : InstrSig τ ε ⥤ Room :=
  Institution.present (Isotope.Institution.LetCase.inst Γ) (equations p Γ)

def algebraIso : algebra (ε := ε) p Γ ≅ Isotope.Institution.LetCase.inst Γ :=
  Institution.toBinary _ (equations p Γ)

variable (D : τ → Type v) [ProductModel D] [UnitModel D] [CoproductModel D]

def relational : InstrSig τ ε ⥤ Room :=
  Institution.present (Isotope.Institution.Relational.LetCase.institution D Γ) (equations p Γ)

def relationalIso : relational (ε := ε) p Γ D ≅ Isotope.Institution.Relational.LetCase.institution D Γ :=
  Institution.toBinary (Isotope.Institution.Relational.LetCase.institution D Γ) (equations p Γ)

variable {p Γ P i} {Q : InstrSig τ ε}

def select (a : Term p ν P.Instr i.depth) (d : Derivation P.Instr Γ i.bound a.lower i.result) :
    Side p Γ P i :=
  ⟨a, ⟨a.lower, d⟩, rfl⟩

/-- Relabel the actual spelling and fold the selected derivation. -/
def map (g : P ⟶ Q) (a : Side p Γ P i) : Side p Γ Q i where
  term := Term.map g.instr a.term
  native := Program.translate g a.native
  agrees := (lower_map _ _).trans ((congrArg (Tm.mapInstr g.instr) a.agrees).trans
    (Isotope.Institution.LetCase.translate_fst Γ g a.native).symm)

def equate (a b : Side p Γ P i) := Tiers.equate (split p Γ P) a b

theorem algebra_map (g : P ⟶ Q) (a b : Side p Γ P i) :
    ((algebra p Γ).map g).sen (equate a b) = equate (map g a) (map g b) :=
  (equations p Γ Q).injective (Institution.map_expand (Isotope.Institution.LetCase.inst Γ) (equations p Γ) g _)

theorem relational_map (g : P ⟶ Q) (a b : Side p Γ P i) :
    ((relational p Γ D).map g).sen (equate a b) = equate (map g a) (map g b) :=
  (equations p Γ Q).injective
    (Institution.map_expand (Isotope.Institution.Relational.LetCase.institution D Γ) (equations p Γ) g _)

/-- Equality of functors includes the action on algebra homomorphisms. -/
theorem algebra_reduct (g : P ⟶ Q) :
    ((algebra p Γ).map g).mod = ((Isotope.Institution.LetCase.inst Γ).map g).mod := rfl

theorem relational_reduct (g : P ⟶ Q) :
    ((relational p Γ D).map g).mod = Isotope.Institution.Relational.Model.reductFunctor D g := rfl

theorem sat_algebra (M : ((algebra p Γ).obj P).Mod) (a b : Side p Γ P i) :
    ((algebra p Γ).obj P).Sat M (equate a b) ↔
      Models.denote M a.native.2 = Models.denote M b.native.2 :=
  Isotope.Institution.LetCase.sat_iff Γ P M a.native.2 b.native.2

theorem sat_relational (M : Isotope.Institution.Relational.Model D P) (a b : Side p Γ P i) :
    ((relational p Γ D).obj P).Sat M (equate a b) ↔
      ∀ (γ : FreeEnv D Γ) (ρ : BoundEnv D i.bound) (y : D i.result),
        a.native.2.denoteRelation D M γ ρ y ↔ b.native.2.denoteRelation D M γ ρ y :=
  Iff.rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Case
