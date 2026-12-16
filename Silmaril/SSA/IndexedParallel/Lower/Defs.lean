module

public import Silmaril.SSA.Isotope.Institution.Parallel.Thms
public import Silmaril.SSA.IndexedParallel.Renaming

/-!
# Lower parallel tiers

New Silmaril constructions motivated by **Neel Krishnaswami**'s *ssa-v2*
(`notes/lab-assertions-par.md`). See `NOTICES/KrishnaswamiSSA` for the
original work and attribution. This extension uses native LetPar and
LetParCase exact derivations. Their value types need only the formers
available in the chosen tier.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]

/-- An exact endpoint of a native observation equation. -/
structure Expr (t : Tier) [CaseTypes t τ] (P : InstrSig τ ε) (Γ : Ctx ν τ)
    {n : Nat} (β : BoundCtx τ n) (A : τ) where
  term : Tm t ν P.Instr n
  typing : Derivation P.Instr Γ β term A

variable {t : Tier} [CaseTypes t τ] {P Q : InstrSig τ ε} {Γ : Ctx ν τ}
  {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Expr

def cast (h : A = B) (a : Expr t P Γ β A) : Expr t P Γ β B := h ▸ a

/-- Apply an instruction to an expression at its declared source type. -/
def op (f : P.Instr) (a : Expr t P Γ β (instrSrc f)) : Expr t P Γ β (instrTrg f) :=
  ⟨_, .op a.typing⟩

/-- Transport the exact input and output indices across the signature map. -/
def relabelOp (σ : P ⟶ Q) (f : P.Instr) (a : Expr t Q Γ β (instrSrc f)) :
    Expr t Q Γ β (instrTrg f) :=
  (op (σ.instr f) (a.cast (σ.source f).symm)).cast (σ.target f)

def let₁ (a : Expr t P Γ β A) (b : Expr t P Γ (.snoc β A) B) : Expr t P Γ β B :=
  ⟨_, .let₁ a.typing b.typing⟩

def pair (a : Expr t P Γ β A) (b : Expr t P Γ β B) : Expr t P Γ β (product A B) :=
  ⟨_, .pair a.typing b.typing⟩

def let₂ {C : τ} (a : Expr t P Γ β (product A B)) (b : Expr t P Γ (.snoc (.snoc β A) B) C) :
    Expr t P Γ β C :=
  ⟨_, .let₂ a.typing b.typing⟩

def inl {h : t.HasCase} (a : Expr t P Γ β A) : Expr t P Γ β (CaseTypes.sum h A B) :=
  ⟨_, .inl a.typing⟩

def inr {h : t.HasCase} (b : Expr t P Γ β B) : Expr t P Γ β (CaseTypes.sum h A B) :=
  ⟨_, .inr b.typing⟩

def case {C : τ} {h : t.HasCase} (e : Expr t P Γ β (CaseTypes.sum h A B))
    (l : Expr t P Γ (.snoc β A) C) (r : Expr t P Γ (.snoc β B) C) : Expr t P Γ β C :=
  ⟨_, .case e.typing l.typing r.typing⟩

def abort {h : t.HasCase} (a : Expr t P Γ β (CaseTypes.zero h)) : Expr t P Γ β A :=
  ⟨_, .abort a.typing⟩

def iter {h : t.HasIter} (a : Expr t P Γ β A)
    (b : Expr t P Γ (.snoc β A) (CaseTypes.sum (Tier.iterHasCase h) B A)) : Expr t P Γ β B :=
  ⟨_, .iter (h := h) a.typing b.typing⟩

def par (a : Expr t P Γ β A) (b : Expr t P Γ β B) : Expr t P Γ β (product A B) :=
  ⟨_, .par a.typing b.typing⟩

/-- Keep exactly the opcode action of native equations, including the proof transports. -/
def map (σ : P ⟶ Q) (a : Expr t P Γ β A) : Expr t Q Γ β A :=
  ⟨_, a.typing.mapInstr σ⟩

/-- Lift a type-preserving renaming through the native binders and both parallel branches. -/
def renameTyping {n k : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ k}
    (r : BoundCtx.Renaming β δ) :
    {a : Tm t ν P.Instr n} → {A : τ} → Derivation P.Instr Γ β a A →
      Derivation P.Instr Γ δ (a.rename r.toFun) A
  | _, _, .fv h => .fv h
  | _, _, .bv (i := i) => r.typed i ▸ .bv
  | _, _, .op ha => .op (renameTyping r ha)
  | _, _, .let₁ ha hb => .let₁ (renameTyping r ha) (renameTyping (r.up _) hb)
  | _, _, .unit => .unit
  | _, _, .pair ha hb => .pair (renameTyping r ha) (renameTyping r hb)
  | _, _, .let₂ ha hb => .let₂ (renameTyping r ha) (renameTyping ((r.up _).up _) hb)
  | _, _, .inl ha => .inl (renameTyping r ha)
  | _, _, .inr ha => .inr (renameTyping r ha)
  | _, _, .case he hl hr => .case (renameTyping r he) (renameTyping (r.up _) hl) (renameTyping (r.up _) hr)
  | _, _, .abort ha => .abort (renameTyping r ha)
  | _, _, .iter ha hb => .iter (renameTyping r ha) (renameTyping (r.up _) hb)
  | _, _, .par ha hb => .par (renameTyping r ha) (renameTyping r hb)

end Expr

/-- Unit, the unique field, or a binary product with the remaining fields. -/
abbrev result (X : Fin k → τ) := IndexedProducts.fold unit product X

/-- The ith branch sees only the ambient contexts. -/
abbrev Branches (t : Tier) [CaseTypes t τ] (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (X : Fin k → τ) :=
  (i : Fin k) → Expr t P Γ β (X i)

/-- A single binary product of results, with parallel branch execution. -/
def gather : {k : Nat} → (X : Fin k → τ) → Branches t P Γ β X → Expr t P Γ β (result X)
  | 0, _, _ => ⟨_, .unit⟩
  | 1, _, e => e 0
  | _+2, X, e => (e 0).par (gather (Fin.tail X) (Fin.tail e))

/-- The corresponding left-to-right computation. -/
def serial : {k : Nat} → (X : Fin k → τ) → Branches t P Γ β X → Expr t P Γ β (result X)
  | 0, _, _ => ⟨_, .unit⟩
  | 1, _, e => e 0
  | _+2, X, e => (e 0).pair (serial (Fin.tail X) (Fin.tail e))

/-- Change bound slots, preserving the exact typing. -/
def rename {m : Nat} {δ : BoundCtx τ m} (r : BoundCtx.Renaming β δ)
    (e : Expr t P Γ β A) : Expr t P Γ δ A := ⟨_, Expr.renameTyping r e.typing⟩

/-- Destructure a *bound value*. Skip the old packed slot under each pair of new binders. -/
def unpack : {n k : Nat} → (β : BoundCtx τ n) → (X : Fin k → τ) →
    Expr t P Γ (scope β X).2 B → Expr t P Γ (.snoc β (result X)) B
  | _, 0, β, _, b => rename (.succ β unit) b
  | _, 1, _, _, b => b
  | _, _+2, β, X, b =>
    Expr.let₂ ⟨_, .bv (i := 0)⟩
      (rename (.underTwoBinders β (result X) (X 0) (result (Fin.tail X)))
        (unpack (.snoc β (X 0)) (Fin.tail X) b))

/-- Run all branches and then the body. At arity two this is the native binary binder. -/
def letPar : {k : Nat} → (X : Fin k → τ) → Branches t P Γ β X →
    Expr t P Γ (scope β X).2 B → Expr t P Γ β B
  | 0, _, _, b => b
  | 1, _, e, b => (e 0).let₁ b
  | _+2, X, e, b => Expr.let₂ (gather X e) (unpack (.snoc β (X 0)) (Fin.tail X) b)

/-- The empty type, a singleton payload, or the unpadded sum of alternatives. -/
abbrev choice (h : t.HasCase) (X : Fin k → τ) :=
  IndexedProducts.fold (CaseTypes.zero h) (CaseTypes.sum h) X

/-- Evaluate the scrutinee even for an empty tuple. The body sees the fields in order. -/
def letTuple : {k : Nat} → (X : Fin k → τ) → Expr t P Γ β (result X) →
    Expr t P Γ (scope β X).2 B → Expr t P Γ β B
  | 0, X, e, b => e.let₁ (unpack β X b)
  | 1, _, e, b => e.let₁ b
  | _+2, X, e, b => e.let₂ (unpack (.snoc β (X 0)) (Fin.tail X) b)

/-- Follow the injection path for the chosen branch. At arity one there is no tag. -/
def tag (h : t.HasCase) : {k : Nat} → (X : Fin k → τ) → (i : Fin k) → Expr t P Γ β (X i) → Expr t P Γ β (choice h X)
  | 0, _, i => i.elim0
  | 1, _, i => Fin.cases id (fun j => j.elim0) i
  | _+2, X, i => Fin.cases (Expr.inl (h := h))
      (fun j a => Expr.inr (h := h) (tag h (Fin.tail X) j a)) i

abbrev Arms (t : Tier) [CaseTypes t τ] (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (X : Fin k → τ) (B : τ) :=
  (i : Fin k) → Expr t P Γ (.snoc β (X i)) B

/-- Keep the chosen payload at variable zero while skipping the right-sum temporary. -/
def tailArms (h : t.HasCase) (X : Fin (k + 1) → τ) (b : Arms t P Γ β X B) :
    Arms t P Γ (.snoc β (choice h (Fin.tail X))) (Fin.tail X) B :=
  fun j => rename (.underBinder β (choice h (Fin.tail X)) (X j.succ)) (b j.succ)

/-- Evaluate the scrutinee once. Only the selected arm runs. -/
def dispatch (h : t.HasCase) : {n k : Nat} → {β : BoundCtx τ n} → (X : Fin k → τ) →
    Expr t P Γ β (choice h X) → Arms t P Γ β X B → Expr t P Γ β B
  | _, 0, _, _, e, _ => Expr.abort (h := h) e
  | _, 1, _, _, e, b => e.let₁ (b 0)
  | _, 2, _, _, e, b => Expr.case (h := h) e (b 0) (b 1)
  | _, _+3, _, X, e, b => Expr.case (h := h) e (b 0)
      (dispatch h (Fin.tail X) ⟨_, .bv (i := 0)⟩ (tailArms h X b))

end Silmaril.SSA.IndexedParallel.Lower
