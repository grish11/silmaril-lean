module

public import Silmaril.Logic.Institution.Basic
public import Silmaril.Semantics.PwT.Denotation.Defs

/-! # Open PwT statements and concrete named results -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution

open CategoryTheory Silmaril.Semantics

/-- A decidable vocabulary of positive identifiers. The two vocabularies
can overlap numerically without identifying a register with a location. -/
structure Signature where
  regs : PwT.Reg → Bool
  locs : PwT.Loc → Bool

def concrete : Signature := ⟨fun _ => true, fun _ => true⟩

abbrev Names (p : PwT.Ident → Bool) := {x // p x = true}

structure Renaming (S T : Signature) where
  reg : Names S.regs ↪ Names T.regs
  loc : Names S.locs ↪ Names T.locs

instance : Category Signature where
  Hom := Renaming
  id _ := ⟨.refl _, .refl _⟩
  comp f g := ⟨f.reg.trans g.reg, f.loc.trans g.loc⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {S T : Signature}

def Names.inclusion (p : PwT.Ident → Bool) : Names p ↪ Names (fun _ => true) where
  toFun x := ⟨x.val, rfl⟩
  inj' _ _ h := Subtype.ext (congrArg (fun i : Names (fun _ => true) => i.val) h)

/-- The canonical binding of each declared name to its own number. -/
def inclusion (S : Signature) : S ⟶ concrete :=
  ⟨Names.inclusion S.regs, Names.inclusion S.locs⟩

/-- Extend a vocabulary map to traverse raw syntax. Scoped statements
never use the fallback. No injectivity outside the vocabulary is assumed. -/
def resolve {p q : PwT.Ident → Bool} (f : Names p ↪ Names q) (x : PwT.Ident) : PwT.Ident :=
  if h : p x = true then (f ⟨x, h⟩).val else x

def renameExpr (f : S ⟶ T) : PwT.Expr → PwT.Expr
  | .val v => .val v
  | .reg r => .reg (resolve f.reg r)
  | .ereg e => .ereg e

/-- Preserve modes, event registers, thread-independent structure and bracketing. -/
def rename (f : S ⟶ T) : PwT.Stmt → PwT.Stmt
  | .skip => .skip
  | .assign r m => .assign (resolve f.reg r) (renameExpr f m)
  | .read r x μ => .read (resolve f.reg r) (resolve f.loc x) μ
  | .write x μ m => .write (resolve f.loc x) μ (renameExpr f m)
  | .fence μ => .fence μ
  | .ite m a b => .ite (renameExpr f m) (rename f a) (rename f b)
  | .seq a b => .seq (rename f a) (rename f b)
  | .par a b => .par (rename f a) (rename f b)

def Scoped (S : Signature) (s : PwT.Stmt) : Prop :=
  (∀ r ∈ s.usedRegs, S.regs r = true) ∧ (∀ x ∈ s.usedLocs, S.locs x = true)

instance (S : Signature) (s : PwT.Stmt) : Decidable (Scoped S s) := by
  unfold Scoped
  infer_instance

/-- Ask whether the given statement has an admitted result, optionally complete. -/
structure Sentence (S : Signature) where
  thread : PwT.ThreadId
  stmt : PwT.Stmt
  scope : Scoped S stmt
  complete : Bool

/-- Entry point for a frontend that already returns closed PwT syntax. -/
def ofStmt (α : PwT.ThreadId) (s : PwT.Stmt) (complete : Bool) : Sentence concrete :=
  ⟨α, s, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, complete⟩

/-- Bind names to the fixed PwT world. Candidates can specify a single
named result or an observation such as a label and dependency pattern. -/
structure Model (S : Signature) where
  binding : S ⟶ concrete
  candidates : Set PwT.Model

namespace Model

/-- Model arrows enlarge the allowed results at a fixed binding. -/
instance : Category (Model S) where
  Hom M N := PLift (M.binding = N.binding ∧ M.candidates ⊆ N.candidates)
  id _ := ⟨rfl, fun _ h => h⟩
  comp f g := ⟨f.down.1.trans g.down.1, fun _ h => g.down.2 (f.down.2 h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def reduct (f : S ⟶ T) (M : Model T) : Model S :=
  ⟨f ≫ M.binding, M.candidates⟩

def reductFunctor (f : S ⟶ T) : Model T ⥤ Model S where
  obj := reduct f
  map h := ⟨congrArg (f ≫ ·) h.down.1, h.down.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Model

/-- Each semantics supplies its own membership and completeness judgments. -/
structure Semantics where
  denotes : PwT.ThreadId → PwT.Stmt → PwT.Model → Prop
  complete : PwT.Model → Prop

def coq : Semantics := ⟨PwT.Denotes, PwT.Model.Complete⟩

def results (D : Semantics) (M : Model S) (φ : Sentence S) : Set PwT.Model :=
  {P | P ∈ M.candidates ∧ D.denotes φ.thread (rename M.binding φ.stmt) P ∧
    (φ.complete = true → D.complete P)}

def Satisfies (D : Semantics) (M : Model S) (φ : Sentence S) : Prop :=
  (results D M φ).Nonempty

end Silmaril.Logic.PwTInstitution
