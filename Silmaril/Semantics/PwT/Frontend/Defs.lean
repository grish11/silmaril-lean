module

public import Silmaril.Semantics.PwT.Frontend.Terms.Defs
public import Silmaril.Semantics.PwT.Denotation.Defs

/-! Fixed-location PwT with pure value trees. The result rules use Coq's
Semantics.v (MIT, see NOTICES/PwT), including its termination clauses. -/

@[expose] public section

namespace Silmaril.Semantics.PwT.Frontend

inductive Command where
  | skip
  | assign (r : Reg) (rhs : Term)
  | load (r : Reg) (x : Cell) (μ : Mode)
  | store (x : Cell) (μ : Mode) (rhs : Term)
  | fence (μ : Mode)
  | ite (test : Term) (yes no : Command)
  | seq (left right : Command)
  | par (left right : Command)
  deriving DecidableEq, Repr

scoped notation:50 r:51 " :=ₚ " t:51 => Command.assign r t

def Names.stmt (f : Names) : Stmt → Stmt
  | .skip => .skip
  | .assign r a => .assign (f.reg r) (f.atom a)
  | .read r x μ => .read (f.reg r) (f.loc x) μ
  | .write x μ a => .write (f.loc x) μ (f.atom a)
  | .fence μ => .fence μ
  | .ite a s t => .ite (f.atom a) (f.stmt s) (f.stmt t)
  | .seq s t => .seq (f.stmt s) (f.stmt t)
  | .par s t => .par (f.stmt s) (f.stmt t)

namespace Command

def ofStmt : Stmt → Command
  | .skip => .skip
  | .assign r a => .assign r (.atom a)
  | .read r x μ => .load r ⟨x⟩ μ
  | .write x μ a => .store ⟨x⟩ μ (.atom a)
  | .fence μ => .fence μ
  | .ite a s t => .ite (.atom a) (ofStmt s) (ofStmt t)
  | .seq s t => .seq (ofStmt s) (ofStmt t)
  | .par s t => .par (ofStmt s) (ofStmt t)

/-- As in Language.v, register occurrences include destinations. -/
def regs : Command → List Reg
  | .skip | .fence _ => []
  | .assign r t => r :: t.regs
  | .load r .. => [r]
  | .store _ _ t => t.regs
  | .ite g a b => g.regs ++ a.regs ++ b.regs
  | .seq a b | .par a b => a.regs ++ b.regs

def cells : Command → List Cell
  | .skip | .fence _ | .assign .. => []
  | .load _ x _ | .store x .. => [x]
  | .ite _ a b | .seq a b | .par a b => a.cells ++ b.cells

def events : Command → List Event
  | .skip | .fence _ | .load .. => []
  | .assign _ t | .store _ _ t => t.events
  | .ite g a b => g.events ++ a.events ++ b.events
  | .seq a b | .par a b => a.events ++ b.events

def rename (f : Names) : Command → Command
  | .skip => .skip
  | .assign r t => .assign (f.reg r) (t.rename f)
  | .load r x μ => .load (f.reg r) ⟨f.loc x.id⟩ μ
  | .store x μ t => .store ⟨f.loc x.id⟩ μ (t.rename f)
  | .fence μ => .fence μ
  | .ite g a b => .ite (g.rename f) (a.rename f) (b.rename f)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .par a b => .par (a.rename f) (b.rename f)

end Command

/-- W1–W6 and the side conditions of Coq WRITE, with symbolic equality
and substitution lifted through the RHS. W3 is entailment. The possibility
test applies even to events whose precondition is false. -/
structure Store (P : Model) (α : ThreadId) (x : Cell) (μ : Mode) (t : Term)
    (v : Event → Value) : Prop where
  exclusive : Exclusive P.events P.pre
  label : ∀ e ∈ P.events, P.label e = ⟨.store .plain μ x.id (v e), α⟩
  pre : ∀ e, (P.pre e).Entails (if e ∈ P.events then t.matchesValue (v e) else .tt)
  outside : ∀ e ∉ P.events, (P.pre e).Equiv .tt
  invariant : ∀ e d u, ((P.pre e).substERegVal d u).Equiv (P.pre e)
  transform : ∀ D p, (P.transform D p).Equiv (t.storePT x P.enabled p)
  termination : P.termination.Equiv P.enabled
  dep : ∀ d e, ¬ P.dep d e
  noERegs : t.events = []
  possible : ∀ e ∈ P.events, (t.matchesValue (v e)).Satisfiable

/-- Direct compositional membership in the set of named models. A guard
may mention event registers. Both branch witnesses are required. -/
def Result (α : ThreadId) : Command → Model → Prop
  | .skip, P => Skip P
  | .assign r t, P => t.events = [] ∧ EmptyEffect P (t.assignPT r)
  | .load r x μ, P => ∃ v g, Read P α r μ x.id v g
  | .store x μ t, P => ∃ v, Store P α x μ t v
  | .fence μ, P => Fence P α μ
  | .ite t a b, P => ∃ A B, Result α a A ∧ Result α b B ∧ Branch P A B t.test
  | .seq a b, P => ∃ A B, Result α a A ∧ Result α b B ∧ Seq P A B
  | .par a b, P => ∃ A B, Result α a A ∧ Result α b B ∧ Par P A B

/-- A concrete empty assignment result. -/
def assigned (r : Reg) (t : Term) : Model :=
  { Model.init with transform := fun _ => t.assignPT r }

/-- One alternative of a symbolic store. Its precondition and termination
are the same RHS equality. The transformer still acts when it is disabled. -/
def stored (α : ThreadId) (x : Cell) (μ : Mode) (t : Term) (e : Event) (v : Value) : Model :=
  let g := t.matchesValue v
  Model.ofNamed [e] (fun _ => ⟨.store .plain μ x.id v, α⟩) (fun _ _ => False)
    (fun _ h => h) (fun h _ => h) (fun d => if d = e then g else .tt)
    (fun _ => t.storePT x g) g

/-- Syntax for a later SPARC bridge. Copies carry a PwT scratch register
per occurrence. No register assignment represents a shared write. -/
inductive Shared where
  | skip
  | put (dst : Cell) (v : UInt8)
  | copy (dst src : Cell) (scratch : Reg)
  | seq (a b : Shared)
  | par (a b : Shared)
  deriving DecidableEq, Repr

def Shared.source : Shared → Stmt
  | .skip => .skip
  | .put x v => .write x.id .relaxed (.val v.toNat)
  | .copy x y r => .seq (.read r y.id .relaxed) (.write x.id .relaxed (.reg r))
  | .seq a b => .seq a.source b.source
  | .par a b => .par a.source b.source

def Shared.command (s : Shared) : Command := .ofStmt s.source

end Silmaril.Semantics.PwT.Frontend
