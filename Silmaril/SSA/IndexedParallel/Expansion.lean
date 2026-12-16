module

public import Silmaril.SSA.IndexedParallel.Syntax

import Silmaril.Proofs.SSA.IndexedParallel.Translate

/-! # Parallel presentations modulo identical typed expansion -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Term
variable {p : Profile}

theorem expand_quote (p : Profile) (a : Expr P Γ β A) : (Term.quote p a).expand = a :=
  Proofs.expand_quote p a

theorem expand_map (σ : P ⟶ Q) (a : Term p P Γ β A) :
    (a.map σ).expand = a.expand.map σ :=
  Proofs.expand_map σ a

theorem quote_map (p : Profile) (σ : P ⟶ Q) (a : Expr P Γ β A) :
    Term.quote p (a.map σ) = (Term.quote p a).map σ :=
  Proofs.quote_map p σ a

theorem indexed_not_injective (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) :
    ¬ Function.Injective (Term.expand : Term .indexed P Γ β Silmaril.unit → Expr P Γ β Silmaril.unit) :=
  Proofs.indexed_not_injective P Γ β

/-- Equate spellings precisely when they lower to the same term *and* derivation. -/
def split (p : Profile) (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (A : τ) :
    IndexedProducts.Split (Term p P Γ β A) (Expr P Γ β A) :=
  ⟨expand, quote p, expand_quote p⟩

theorem class_roundTrip (a : Term p P Γ β A) :
    (split p P Γ β A).classOf (quote p a.expand) = (split p P Γ β A).classOf a :=
  (split p P Γ β A).quote_expand_class a

end Term
end Silmaril.SSA.IndexedParallel
