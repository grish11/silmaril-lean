module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Semantics.Thms

/-! # Simultaneous substitution of the shared captures of a flat graph -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v
variable {Φ : Type u} {p : Profile} {l n m b e : Nat}

namespace Operand

open LetCase.LocallyNameless (Tm)

def rename {n m : Nat} (ρ : Fin n → Fin m) : Operand p Φ n → Operand p Φ m
  | .bv i => .bv (ρ i)
  | .op f a => .op f (a.rename ρ)
  | .tuple h a => .tuple h (fun i => (a i).rename ρ)
  | .get h i a => .get h i (a.rename ρ)
  | .inj h i a => .inj h i (a.rename ρ)
  | .let₁ a b => .let₁ (a.rename ρ) (b.rename (Tm.up ρ))
  | .split h a b => .split h (a.rename ρ) (b.rename (Tm.up (Tm.up ρ)))
  | .matchSum h a b => .matchSum h (a.rename ρ) (fun j => (b j).rename (Tm.up ρ))

def up (σ : Fin n → Operand p Φ m) : Fin (n + 1) → Operand p Φ (m + 1) :=
  Fin.cases (.bv 0) (fun i => (σ i).rename Fin.succ)

def subst {n m : Nat} (σ : Fin n → Operand p Φ m) : Operand p Φ n → Operand p Φ m
  | .bv i => σ i
  | .op f a => .op f (a.subst σ)
  | .tuple h a => .tuple h (fun i => (a i).subst σ)
  | .get h i a => .get h i (a.subst σ)
  | .inj h i a => .inj h i (a.subst σ)
  | .let₁ a b => .let₁ (a.subst σ) (b.subst (up σ))
  | .split h a b => .split h (a.subst σ) (b.subst (up (up σ)))
  | .matchSum h a b => .matchSum h (a.subst σ) (fun j => (b j).subst (up σ))

/-- Extend a finite substitution for use with the ordinary de Bruijn calculus. -/
def toExprSub (σ : Fin n → Operand p Φ m) (i : Nat) : Expr p Φ :=
  if h : i < n then (σ ⟨i, h⟩).erase else .var i

def TypedSub {τ : Type v} [TypeFormers τ] [HasTy Φ τ] (β : BoundCtx τ n)
    (δ : BoundCtx τ m) (σ : Fin n → Operand p Φ m) : Prop :=
  ∀ i, Typed δ (σ i) (β.get i)

end Operand

/-- Keep all labels and spellings. Substitution crosses the payload binder of each arm. -/
def Flat.subst {n m : Nat} (σ : Fin n → Operand p Φ m) : Flat p Φ l n → Flat p Φ l m
  | .br i a => .br i (a.subst σ)
  | .let₁ a r => .let₁ (a.subst σ) (r.subst (Operand.up σ))
  | .split f a r => .split f (a.subst σ) (r.subst (Operand.up (Operand.up σ)))
  | .switch f a r => .switch f (a.subst σ) (fun i => (r i).subst (Operand.up σ))

def FiniteCFG.subst (σ : Fin n → Operand p Φ m) (g : FiniteCFG p Φ b e n) :
    FiniteCFG p Φ b e m :=
  ⟨g.entry.subst σ, fun i => (g.block i).subst (Operand.up σ)⟩

/-- View a relocated block as an indexed tree without CFGs. At arity zero
the sum elimination goes in the jump operand. -/
def Flat.toRegion (ι : Fin l → Fin m) (target : Fin m) : {n : Nat} → Flat p Φ l n → Region p Φ
  | _, .br i a => .br (ι i).val a.erase
  | _, .let₁ a r => .let₁ a.erase (r.toRegion ι target)
  | _, .split f a r => .split f a.erase (r.toRegion ι target)
  | _, .switch (k := 0) f a _ => .br target.val (.matchSum f a.erase Fin.elim0)
  | _, .switch (k := _ + 1) f a r => .matchSum f a.erase (fun i => (r i).toRegion ι target)

def FiniteCFG.toRegion (target : Fin (b + e)) (g : FiniteCFG p Φ b e n) : Region p Φ :=
  .cfg (g.entry.toRegion id target) b (fun i => (g.block i).toRegion id target)

end Silmaril.SSA.IndexedLambdaSSA
