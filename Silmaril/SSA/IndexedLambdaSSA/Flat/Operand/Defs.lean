module

public import Silmaril.SSA.IndexedLambdaSSA.Typing.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Flat.InstructionMap.Thms

/-!
# Scoped indexed operands for flat λSSA

A new Silmaril presentation of the expression calculus of Jad Ghalayini
and Neel Krishnaswami. Expansion targets positional LetCase, so a flat
operand has neither free variables nor iteration.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope
open IndexedProducts (fold)

universe u v w

variable {p : Profile} {k n : Nat} {Φ : Type u} {Ψ : Type v}

/-- Every variable is bounded by the ambient scope and the intervening binders. -/
inductive Operand (p : Profile) (Φ : Type u) : Nat → Type u
  | bv {n : Nat} (i : Fin n) : Operand p Φ n
  | op {n : Nat} (f : Φ) (a : Operand p Φ n) : Operand p Φ n
  | let₁ {n : Nat} (a : Operand p Φ n) (b : Operand p Φ (n + 1)) : Operand p Φ n
  | tuple {n k : Nat} (form : Spelling p k) (args : Fin k → Operand p Φ n) : Operand p Φ n
  | get {n k : Nat} (form : Spelling p k) (i : Fin k) (a : Operand p Φ n) : Operand p Φ n
  | split {n : Nat} (form : Spelling p 2) (a : Operand p Φ n) (b : Operand p Φ (n + 2)) : Operand p Φ n
  | inj {n k : Nat} (form : Spelling p k) (i : Fin k) (a : Operand p Φ n) : Operand p Φ n
  | matchSum {n k : Nat} (form : Spelling p k) (a : Operand p Φ n)
      (arms : Fin k → Operand p Φ (n + 1)) : Operand p Φ n

namespace Operand

open LetCase.LocallyNameless (Tm)

/-- Lower a compact sum. Right arms keep the payload above the hidden binder. -/
def dispatch : {k n : Nat} → Tm Empty Φ n → (Fin k → Tm Empty Φ (n + 1)) → Tm Empty Φ n
  | 0, _, a, _ => .abort a
  | 1, _, a, b => .let₁ a (b 0)
  | 2, _, a, b => .case a (b 0) (b 1)
  | _ + 3, _, a, b => .case a (b 0)
      (dispatch (.bv 0) (fun j => (b j.succ).underBinder))

def project (i : Fin k) (a : Tm Empty Φ n) : Tm Empty Φ n :=
  field (fun t => .let₂ t (.bv 1)) (fun t => .let₂ t (.bv 0)) i a

def expand : {n : Nat} → Operand p Φ n → Tm Empty Φ n
  | _, .bv i => .bv i
  | _, .op f a => .op f a.expand
  | _, .let₁ a b => .let₁ a.expand b.expand
  | _, .tuple _ a => fold .unit .pair (fun j => (a j).expand)
  | _, .get _ i a => project i a.expand
  | _, .split _ a b => .let₂ a.expand b.expand
  | _, .inj _ i a => tag .inl .inr i a.expand
  | _, .matchSum _ a b => dispatch a.expand (fun j => (b j).expand)

def quote (p : Profile) : {n : Nat} → Tm Empty Φ n → Operand p Φ n
  | _, .fv x => x.elim
  | _, .bv i => .bv i
  | _, .op f a => .op f (quote p a)
  | _, .let₁ a b => .let₁ (quote p a) (quote p b)
  | _, .unit => .tuple p.nil Fin.elim0
  | _, .pair a b => .tuple p.pair (Fin.cases (quote p a) (fun _ => quote p b))
  | _, .let₂ a b => .split p.pair (quote p a) (quote p b)
  | _, .inl a => .inj p.pair 0 (quote p a)
  | _, .inr a => .inj p.pair 1 (quote p a)
  | _, .case a l r => .matchSum p.pair (quote p a) (Fin.cases (quote p l) (fun _ => quote p r))
  | _, .abort a => .matchSum p.nil (quote p a) Fin.elim0

def mapInstr {n : Nat} (g : Φ → Ψ) : Operand p Φ n → Operand p Ψ n
  | .bv i => .bv i
  | .op f a => .op (g f) (a.mapInstr g)
  | .tuple h a => .tuple h (fun i => (a i).mapInstr g)
  | .get h i a => .get h i (a.mapInstr g)
  | .inj h i a => .inj h i (a.mapInstr g)
  | .let₁ a b => .let₁ (a.mapInstr g) (b.mapInstr g)
  | .split h a b => .split h (a.mapInstr g) (b.mapInstr g)
  | .matchSum h a b => .matchSum h (a.mapInstr g) (fun j => (b j).mapInstr g)

/-- Forget only the bounds. This relates operand typing and evaluation to indexed expressions. -/
def erase : {n : Nat} → Operand p Φ n → Expr p Φ
  | _, .bv i => .var i.val
  | _, .op f a => .op f a.erase
  | _, .let₁ a b => .let₁ a.erase b.erase
  | _, .tuple h a => .tuple h (fun j => (a j).erase)
  | _, .get h i a => .get h i a.erase
  | _, .split h a b => .split h a.erase b.erase
  | _, .inj h i a => .inj h i a.erase
  | _, .matchSum h a b => .matchSum h a.erase (fun j => (b j).erase)

/-- Heterogeneous field and arm typing on the written syntax. -/
abbrev Typed {τ : Type w} [TypeFormers τ] [HasTy Φ τ]
    (β : BoundCtx τ n) (a : Operand p Φ n) (A : τ) :=
  Expr.Typed β.toList a.erase A

end Operand

end Silmaril.SSA.IndexedLambdaSSA
