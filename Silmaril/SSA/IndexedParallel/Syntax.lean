module

public import Silmaril.SSA.IndexedParallel.Equations

/-! # Intrinsically typed parallel syntax and exact binary expansion -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]

open Parallel (Derivation)

set_option autoImplicit true in
/-- The profile controls the spelling of parallel nodes. Sequential constructs
and their binding conventions are those of native LetParIter. -/
inductive Term (p : Profile) (P : InstrSig τ ε) (Γ : Ctx ν τ) :
    {n : Nat} → BoundCtx τ n → τ → Type (max u w) where
  | fv {x : ν} : Γ.lookup x = some A → Term p P Γ β A
  | bv (i : Fin n) : Term p P Γ β (β.get i)
  | unit : Term p P Γ β unit
  | op (f : P.Instr) : Term p P Γ β (instrSrc f) → Term p P Γ β (instrTrg f)
  | let₁ : Term p P Γ β A → Term p P Γ (.snoc β A) B → Term p P Γ β B
  | pair : Term p P Γ β A → Term p P Γ β B → Term p P Γ β (product A B)
  | let₂ : Term p P Γ β (product A B) → Term p P Γ (.snoc (.snoc β A) B) C → Term p P Γ β C
  | inl : Term p P Γ β A → Term p P Γ β (coprod A B)
  | inr : Term p P Γ β B → Term p P Γ β (coprod A B)
  | case : Term p P Γ β (coprod A B) → Term p P Γ (.snoc β A) C →
      Term p P Γ (.snoc β B) C → Term p P Γ β C
  | abort : Term p P Γ β empty → Term p P Γ β A
  | iter : Term p P Γ β A → Term p P Γ (.snoc β A) (coprod B A) → Term p P Γ β B
  | par (s : Spelling p k) (X : Fin k → τ) :
      ((i : Fin k) → Term p P Γ β (X i)) → Term p P Γ β (result X)
  | bindPar (s : Spelling p k) (X : Fin k → τ) :
      ((i : Fin k) → Term p P Γ β (X i)) → Term p P Γ (scope β X).2 B → Term p P Γ β B

namespace Term
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}
variable {p : Profile}

def expand : {n : Nat} → {β : BoundCtx τ n} → {A : τ} → Term p P Γ β A → Expr P Γ β A
  | _, _, _, .fv h => ⟨_, .fv h⟩
  | _, _, _, .bv i => ⟨.bv i, .bv⟩
  | _, _, _, .unit => ⟨_, .unit⟩
  | _, _, _, .op f a => (expand a).op f
  | _, _, _, .let₁ a b => Expr.let₁ (expand a) (expand b)
  | _, _, _, .pair a b => Expr.pair (expand a) (expand b)
  | _, _, _, .let₂ a b => Expr.let₂ (expand a) (expand b)
  | _, _, _, .inl a => Expr.inl (h := LetParIter.hasCase) (expand a)
  | _, _, _, .inr b => Expr.inr (h := LetParIter.hasCase) (expand b)
  | _, _, _, .case a l r => Expr.case (h := LetParIter.hasCase) (expand a) (expand l) (expand r)
  | _, _, _, .abort a => Expr.abort (h := LetParIter.hasCase) (expand a)
  | _, _, _, .iter a b => Expr.iter (h := rfl) (expand a) (expand b)
  | _, _, _, .par _ X e => gather X (fun i => expand (e i))
  | _, _, _, .bindPar _ X e b => letPar X (fun i => expand (e i)) (expand b)
termination_by structural _ _ _ a => a

/-- Reconstruct a binary fork with the profile's canonical arity-two spelling. -/
def par₂ (a : Term p P Γ β A) (b : Term p P Γ β B) : Term p P Γ β (product A B) :=
  par p.pair (Fin.cons A (fun _ => B)) (Fin.cons a (fun _ => b))

def quoteDerivation (p : Profile) :
    {n : Nat} → {β : BoundCtx τ n} → {t : LetParIter.Tm ν P.Instr n} → {A : τ} →
    Derivation P.Instr Γ β t A → Term p P Γ β A
  | _, _, _, _, .fv h => .fv h
  | _, _, _, _, .bv (i := i) => .bv i
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .op (f := f) a => .op f (quoteDerivation p a)
  | _, _, _, _, .let₁ a b => .let₁ (quoteDerivation p a) (quoteDerivation p b)
  | _, _, _, _, .pair a b => .pair (quoteDerivation p a) (quoteDerivation p b)
  | _, _, _, _, .let₂ a b => .let₂ (quoteDerivation p a) (quoteDerivation p b)
  | _, _, _, _, .inl a => .inl (quoteDerivation p a)
  | _, _, _, _, .inr b => .inr (quoteDerivation p b)
  | _, _, _, _, .case a l r => .case (quoteDerivation p a) (quoteDerivation p l) (quoteDerivation p r)
  | _, _, _, _, .abort a => .abort (quoteDerivation p a)
  | _, _, _, _, .iter a b => .iter (quoteDerivation p a) (quoteDerivation p b)
  | _, _, _, _, .par a b => par₂ (quoteDerivation p a) (quoteDerivation p b)
termination_by structural _ _ _ _ d => d

def quote (p : Profile) (a : Expr P Γ β A) : Term p P Γ β A := quoteDerivation p a.typing

def cast (h : A = B) (a : Term p P Γ β A) : Term p P Γ β B := h ▸ a

def relabelOp (σ : P ⟶ Q) (f : P.Instr) (a : Term p Q Γ β (instrSrc f)) :
    Term p Q Γ β (instrTrg f) :=
  (op (σ.instr f) (a.cast (σ.source f).symm)).cast (σ.target f)

/-- Relabel at every leaf without normalizing a parallel node or changing its arity. -/
def map (σ : P ⟶ Q) :
    {n : Nat} → {β : BoundCtx τ n} → {A : τ} → Term p P Γ β A → Term p Q Γ β A
  | _, _, _, .fv h => .fv h
  | _, _, _, .bv i => .bv i
  | _, _, _, .unit => .unit
  | _, _, _, .op f a => relabelOp σ f (map σ a)
  | _, _, _, .let₁ a b => .let₁ (map σ a) (map σ b)
  | _, _, _, .pair a b => .pair (map σ a) (map σ b)
  | _, _, _, .let₂ a b => .let₂ (map σ a) (map σ b)
  | _, _, _, .inl a => .inl (map σ a)
  | _, _, _, .inr b => .inr (map σ b)
  | _, _, _, .case a l r => .case (map σ a) (map σ l) (map σ r)
  | _, _, _, .abort a => .abort (map σ a)
  | _, _, _, .iter a b => .iter (map σ a) (map σ b)
  | _, _, _, .par s X e => .par s X (fun i => map σ (e i))
  | _, _, _, .bindPar s X e b => .bindPar s X (fun i => map σ (e i)) (map σ b)
termination_by structural _ _ _ a => a

end Term
end Silmaril.SSA.IndexedParallel
