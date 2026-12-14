module

public import Silmaril.Semantics.PwT.Frontend.Defs
public import Silmaril.Semantics.PwT.Frontend.Terms.Thms
public import Silmaril.Semantics.PwT.Denotation.Thms
import Silmaril.Proofs.Semantics.PwT.Frontend.Commands

public section

namespace Silmaril.Semantics.PwT.Frontend

theorem command_id (c : Command) : c.rename {} = c :=
  Proofs.Semantics.PwT.Frontend.command_id c

theorem command_comp (c : Command) (g f : Names) :
    (c.rename f).rename g = c.rename (g.comp f) :=
  Proofs.Semantics.PwT.Frontend.command_comp c g f

theorem rename_ofStmt (s : Stmt) (f : Names) :
    (Command.ofStmt s).rename f = Command.ofStmt (f.stmt s) :=
  Proofs.Semantics.PwT.Frontend.rename_ofStmt s f

theorem source_support (s : Stmt) :
    (Command.ofStmt s).regs = s.usedRegs ∧
    (Command.ofStmt s).cells.map Cell.id = s.usedLocs ∧
    ((Command.ofStmt s).events = [] ↔ s.NoERegs) :=
  Proofs.Semantics.PwT.Frontend.source_support s

theorem store_atom (P : Model) (α : ThreadId) (x : Cell) (μ : Mode)
    (a : Expr) (v : Event → Value) :
    Store P α x μ (.atom a) v ↔ Write P α x.id a μ v :=
  Proofs.Semantics.PwT.Frontend.store_atom P α x μ a v

/-- Conservativity for each exact result, including termination and all
transformer indices. No restriction on guards or memory modes. -/
theorem result_ofStmt (α : ThreadId) (s : Stmt) (P : Model) :
    Result α (.ofStmt s) P ↔ Denotes α s P :=
  Proofs.Semantics.PwT.Frontend.result_ofStmt α s P

theorem renamed_result (α : ThreadId) (s : Stmt) (f : Names) (P : Model) :
    Result α ((Command.ofStmt s).rename f) P ↔ Denotes α (f.stmt s) P :=
  Proofs.Semantics.PwT.Frontend.renamed_result α s f P

theorem shared_result (s : Shared) (α : ThreadId) (P : Model) :
    Result α s.command P ↔ Denotes α s.source P :=
  Proofs.Semantics.PwT.Frontend.shared_result s α P

/-! ## Effects and well-formedness -/

theorem assign_effect {α : ThreadId} {r : Reg} {t : Term} {P : Model}
    (h : Result α (.assign r t) P) :
    P.events = [] ∧ P.termination.Tautology ∧
      ∀ D p w, (P.transform D p).Holds w ↔ p.Holds (w.setReg r (t.eval w)) :=
  Proofs.Semantics.PwT.Frontend.assign_effect h

theorem store_effect {α : ThreadId} {x : Cell} {μ : Mode} {t : Term} {P : Model}
    (h : Result α (.store x μ t) P) :
    P.termination.Equiv P.enabled ∧
      ∀ D p w, (P.transform D p).Holds w ↔
        p.Holds ((w.setQ x.id (P.enabled.eval w)).setLoc x.id (t.eval w)) :=
  Proofs.Semantics.PwT.Frontend.store_effect h

theorem result_wf {α : ThreadId} {c : Command} {P : Model} (h : Result α c P) : P.WF :=
  Proofs.Semantics.PwT.Frontend.result_wf h

/-! ## Concrete witnesses -/

theorem assigned_result (α : ThreadId) (r : Reg) (t : Term) (ht : t.events = []) :
    Result α (.assign r t) (assigned r t) :=
  Proofs.Semantics.PwT.Frontend.assigned_result α r t ht

theorem stored_result (α : ThreadId) (x : Cell) (μ : Mode) (t : Term) (e : Event) (v : Value)
    (ht : t.events = []) (hv : ∃ w, t.eval w = v) :
    Result α (.store x μ t) (stored α x μ t e v) :=
  Proofs.Semantics.PwT.Frontend.stored_result α x μ t e v ht hv

theorem stored_terminates (α : ThreadId) (x : Cell) (μ : Mode) (t : Term)
    (e : Event) (v : Value) (w : World) :
    (stored α x μ t e v).termination.Holds w ↔ t.eval w = v :=
  Proofs.Semantics.PwT.Frontend.stored_terminates α x μ t e v w

/-- A statement conditional with two local assignments has a concrete
result given by a single assignment of a symbolic value. -/
theorem conditional_result (α : ThreadId) (r : Reg) (g a b : Term)
    (hg : g.events = []) (ha : a.events = []) (hb : b.events = []) :
    Result α (.ite g (.assign r a) (.assign r b)) (assigned r (g.select a b)) :=
  Proofs.Semantics.PwT.Frontend.conditional_result α r g a b hg ha hb

/-- Prefix any suffix result by a local assignment. The witness keeps
its events and pulls back preconditions, postconditions and termination. -/
theorem prefix_assignment {α : ThreadId} {c : Command} {B : Model}
    (h : Result α c B) (r : Reg) (t : Term) (ht : t.events = []) :
    ∃ P, Result α (.seq (.assign r t) c) P ∧ P.events = B.events ∧
      (∀ e ∈ B.events, ∀ w, (P.pre e).Holds w ↔ (B.pre e).Holds (w.setReg r (t.eval w))) ∧
      (∀ D p w, (P.transform D p).Holds w ↔ (B.transform D p).Holds (w.setReg r (t.eval w))) ∧
      (∀ w, P.termination.Holds w ↔ B.termination.Holds (w.setReg r (t.eval w))) :=
  Proofs.Semantics.PwT.Frontend.prefix_assignment h r t ht

end Silmaril.Semantics.PwT.Frontend
