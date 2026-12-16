module

public import Silmaril.SSA.IndexedParallel.Lower.Defs

/-! # Ordered and mixed syntax, without iteration in either tier -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]

set_option autoImplicit true in
/-- The profile controls products, coproducts and parallel nodes at every depth.
A tag or switch requires case analysis at this tier. There is no loop constructor. -/
inductive Term (t : Tier) [CaseTypes t τ] (p : Profile) (P : InstrSig τ ε) (Γ : Ctx ν τ) :
    {n : Nat} → BoundCtx τ n → τ → Type (max u w) where
  | fv {x : ν} : Γ.lookup x = some A → Term t p P Γ β A
  | bv (i : Fin n) : Term t p P Γ β (β.get i)
  | op (f : P.Instr) : Term t p P Γ β (instrSrc f) → Term t p P Γ β (instrTrg f)
  | let₁ : Term t p P Γ β A → Term t p P Γ (.snoc β A) B → Term t p P Γ β B
  | tuple (s : Spelling p k) (X : Fin k → τ) :
      ((i : Fin k) → Term t p P Γ β (X i)) → Term t p P Γ β (result X)
  | letTuple (s : Spelling p k) (X : Fin k → τ) :
      Term t p P Γ β (result X) → Term t p P Γ (scope β X).2 B → Term t p P Γ β B
  | tag (h : t.HasCase) (s : Spelling p k) (X : Fin k → τ) (i : Fin k) :
      Term t p P Γ β (X i) → Term t p P Γ β (choice h X)
  | switch (h : t.HasCase) (s : Spelling p k) (X : Fin k → τ) :
      Term t p P Γ β (choice h X) → ((i : Fin k) → Term t p P Γ (.snoc β (X i)) B) → Term t p P Γ β B
  | par (s : Spelling p k) (X : Fin k → τ) :
      ((i : Fin k) → Term t p P Γ β (X i)) → Term t p P Γ β (result X)
  | bindPar (s : Spelling p k) (X : Fin k → τ) :
      ((i : Fin k) → Term t p P Γ β (X i)) → Term t p P Γ (scope β X).2 B → Term t p P Γ β B

namespace Term
variable {t : Tier} [CaseTypes t τ]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}
variable {p : Profile}

def expand : {n : Nat} → {β : BoundCtx τ n} → {A : τ} → Term t p P Γ β A → Expr t P Γ β A
  | _, _, _, .fv h => ⟨_, .fv h⟩
  | _, _, _, .bv i => ⟨.bv i, .bv⟩
  | _, _, _, .op f a => (expand a).op f
  | _, _, _, .let₁ a b => Expr.let₁ (expand a) (expand b)
  | _, _, _, .tuple _ X e => serial X (fun i => expand (e i))
  | _, _, _, .letTuple _ X a b => Lower.letTuple X (expand a) (expand b)
  | _, _, _, .tag h _ X i a => Lower.tag h X i (expand a)
  | _, _, _, .switch h _ X a b => dispatch h X (expand a) (fun i => expand (b i))
  | _, _, _, .par _ X e => gather X (fun i => expand (e i))
  | _, _, _, .bindPar _ X e b => letPar X (fun i => expand (e i)) (expand b)
termination_by structural _ _ _ a => a

/-- The nullary and binary construction names use the profile's own spelling. -/
def unit : Term t p P Γ β Silmaril.unit := .tuple p.nil Fin.elim0 (fun i => i.elim0)

def pair (a : Term t p P Γ β A) (b : Term t p P Γ β B) : Term t p P Γ β (product A B) :=
  .tuple p.pair (Fin.cons A (fun _ => B)) (Fin.cons a (fun _ => b))

def let₂ (a : Term t p P Γ β (product A B)) (b : Term t p P Γ (.snoc (.snoc β A) B) C) :
    Term t p P Γ β C :=
  .letTuple p.pair (Fin.cons A (fun _ => B)) a b

def inl {h : t.HasCase} (a : Term t p P Γ β A) : Term t p P Γ β (CaseTypes.sum h A B) :=
  .tag h p.pair (Fin.cons A (fun _ => B)) 0 a

def inr {h : t.HasCase} (b : Term t p P Γ β B) : Term t p P Γ β (CaseTypes.sum h A B) :=
  .tag h p.pair (Fin.cons A (fun _ => B)) 1 b

def case {h : t.HasCase} (a : Term t p P Γ β (CaseTypes.sum h A B))
    (l : Term t p P Γ (.snoc β A) C) (r : Term t p P Γ (.snoc β B) C) : Term t p P Γ β C :=
  .switch h p.pair (Fin.cons A (fun _ => B)) a (Fin.cons l (fun _ => r))

def abort {h : t.HasCase} (a : Term t p P Γ β (CaseTypes.zero h)) : Term t p P Γ β A :=
  .switch h p.nil Fin.elim0 a (fun i => i.elim0)

/-- Reconstruct a binary fork with the profile's canonical arity-two spelling. -/
def par₂ (a : Term t p P Γ β A) (b : Term t p P Γ β B) : Term t p P Γ β (product A B) :=
  par p.pair (Fin.cons A (fun _ => B)) (Fin.cons a (fun _ => b))

def quoteDerivation (ht : t ≠ .iter) (p : Profile) :
    {n : Nat} → {β : BoundCtx τ n} → {a : Tm t ν P.Instr n} → {A : τ} →
    Derivation P.Instr Γ β a A → Term t p P Γ β A
  | _, _, _, _, .fv h => .fv h
  | _, _, _, _, .bv (i := i) => .bv i
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .op (f := f) a => .op f (quoteDerivation ht p a)
  | _, _, _, _, .let₁ a b => .let₁ (quoteDerivation ht p a) (quoteDerivation ht p b)
  | _, _, _, _, .pair a b => .pair (quoteDerivation ht p a) (quoteDerivation ht p b)
  | _, _, _, _, .let₂ a b => .let₂ (quoteDerivation ht p a) (quoteDerivation ht p b)
  | _, _, _, _, .inl (h := h) a => .inl (h := h) (quoteDerivation ht p a)
  | _, _, _, _, .inr (h := h) b => .inr (h := h) (quoteDerivation ht p b)
  | _, _, _, _, .case (h := h) a l r =>
      .case (h := h) (quoteDerivation ht p a) (quoteDerivation ht p l) (quoteDerivation ht p r)
  | _, _, _, _, .abort (h := h) a => .abort (h := h) (quoteDerivation ht p a)
  | _, _, _, _, .iter (h := hi) _ _ => (ht hi).elim
  | _, _, _, _, .par a b => par₂ (quoteDerivation ht p a) (quoteDerivation ht p b)
termination_by structural _ _ _ _ d => d

def quote (ht : t ≠ .iter) (p : Profile) (a : Expr t P Γ β A) : Term t p P Γ β A :=
  quoteDerivation ht p a.typing

def cast (h : A = B) (a : Term t p P Γ β A) : Term t p P Γ β B := h ▸ a

/-- Access a bound field by its branch position in the flat scope. -/
def slot (β : BoundCtx τ n) (X : Fin k → τ) (i : Fin k) : Term t p P Γ (scope β X).2 (X i) :=
  let j := fieldRef β X i
  cast j.2 (.bv j.1)

/-- Read field i of an evaluated tuple. The other fields are still computed. -/
def get (s : Spelling p k) (X : Fin k → τ) (i : Fin k) (a : Term t p P Γ β (result X)) :
    Term t p P Γ β (X i) :=
  .letTuple s X a (slot β X i)

def relabelOp (σ : P ⟶ Q) (f : P.Instr) (a : Term t p Q Γ β (instrSrc f)) :
    Term t p Q Γ β (instrTrg f) :=
  (op (σ.instr f) (a.cast (σ.source f).symm)).cast (σ.target f)

/-- Relabel at every leaf without normalizing a node or changing its arity. -/
def map (σ : P ⟶ Q) :
    {n : Nat} → {β : BoundCtx τ n} → {A : τ} → Term t p P Γ β A → Term t p Q Γ β A
  | _, _, _, .fv h => .fv h
  | _, _, _, .bv i => .bv i
  | _, _, _, .op f a => relabelOp σ f (map σ a)
  | _, _, _, .let₁ a b => .let₁ (map σ a) (map σ b)
  | _, _, _, .tuple s X e => .tuple s X (fun i => map σ (e i))
  | _, _, _, .letTuple s X a b => .letTuple s X (map σ a) (map σ b)
  | _, _, _, .tag h s X i a => .tag h s X i (map σ a)
  | _, _, _, .switch h s X a b => .switch h s X (map σ a) (fun i => map σ (b i))
  | _, _, _, .par s X e => .par s X (fun i => map σ (e i))
  | _, _, _, .bindPar s X e b => .bindPar s X (fun i => map σ (e i)) (map σ b)
termination_by structural _ _ _ a => a

end Term
end Silmaril.SSA.IndexedParallel.Lower
