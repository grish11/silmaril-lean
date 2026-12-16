module

public import Silmaril.SSA.IndexedParallel.Lower.Syntax
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Translate

/-! # Exact round trips and naturality under opcode relabelling -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]
variable {t : Tier} [CaseTypes t τ] {P Q : InstrSig τ ε} {Γ : Ctx ν τ}
  {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Term
variable {p : Profile}

theorem expand_unit : (unit : Term t p P Γ β Silmaril.unit).expand = ⟨_, .unit⟩ := rfl

theorem expand_pair (a : Term t p P Γ β A) (b : Term t p P Γ β B) :
    (a.pair b).expand = a.expand.pair b.expand := rfl

theorem expand_let₂ (a : Term t p P Γ β (product A B)) (b : Term t p P Γ (.snoc (.snoc β A) B) C) :
    (a.let₂ b).expand = a.expand.let₂ b.expand := rfl

theorem expand_par₂ (a : Term t p P Γ β A) (b : Term t p P Γ β B) :
    (a.par₂ b).expand = a.expand.par b.expand := rfl

theorem expand_inl {h : t.HasCase} (a : Term t p P Γ β A) :
    (a.inl (h := h) (B := B)).expand = a.expand.inl (h := h) := rfl

theorem expand_inr {h : t.HasCase} (b : Term t p P Γ β B) :
    (b.inr (h := h) (A := A)).expand = b.expand.inr (h := h) := rfl

theorem expand_case {h : t.HasCase} (a : Term t p P Γ β (CaseTypes.sum h A B))
    (l : Term t p P Γ (.snoc β A) C) (r : Term t p P Γ (.snoc β B) C) :
    (a.case l r).expand = Expr.case (h := h) a.expand l.expand r.expand := rfl

theorem expand_abort {h : t.HasCase} (a : Term t p P Γ β (CaseTypes.zero h)) :
    (a.abort (A := A)).expand = a.expand.abort (h := h) := rfl

theorem expand_quote (ht : t ≠ .iter) (p : Profile) (a : Expr t P Γ β A) : (Term.quote ht p a).expand = a :=
  Proofs.expand_quote ht p a

/-- Opcode relabelling is functorial even before taking classes. -/
@[simp] theorem map_id (a : Term t p P Γ β A) : a.map (𝟙 P) = a :=
  Proofs.term_map_id a

theorem map_comp {R : InstrSig τ ε} (σ : P ⟶ Q) (θ : Q ⟶ R) (a : Term t p P Γ β A) :
    (a.map σ).map θ = a.map (σ ≫ θ) :=
  Proofs.term_map_comp σ θ a

theorem expand_map (σ : P ⟶ Q) (a : Term t p P Γ β A) :
    (a.map σ).expand = a.expand.map σ :=
  Proofs.expand_map σ a

theorem quote_map (ht : t ≠ .iter) (p : Profile) (σ : P ⟶ Q) (a : Expr t P Γ β A) :
    Term.quote ht p (a.map σ) = (Term.quote ht p a).map σ :=
  Proofs.quote_map ht p σ a

theorem indexed_not_injective (t : Tier) [CaseTypes t τ] (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) :
    ¬ Function.Injective (Term.expand : Term t .indexed P Γ β Silmaril.unit → Expr t P Γ β Silmaril.unit) :=
  Proofs.indexed_not_injective t P Γ β

/-- Equate spellings precisely when they lower to the same term *and* derivation. -/
def split (ht : t ≠ .iter) (p : Profile) (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (A : τ) :
    IndexedProducts.Split (Term t p P Γ β A) (Expr t P Γ β A) :=
  ⟨expand, quote ht p, expand_quote ht p⟩

theorem class_roundTrip (ht : t ≠ .iter) (a : Term t p P Γ β A) :
    (split ht p P Γ β A).classOf (quote ht p a.expand) = (split ht p P Γ β A).classOf a :=
  (split ht p P Γ β A).quote_expand_class a

end Term
end Silmaril.SSA.IndexedParallel.Lower
