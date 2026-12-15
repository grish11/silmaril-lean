module

public import Silmaril.Semantics.PwT.Frontend.Defs
public import Silmaril.Semantics.PwT.Frontend.Terms.Thms
public import Silmaril.Semantics.PwT.Denotation.Thms
import Silmaril.Semantics.PwT.Sequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Frontend
open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Frontend

theorem command_id (c : Command) : c.rename {} = c := by
  induction c <;> simp [Command.rename, rename_id, *]

theorem command_comp (c : Command) (g f : Names) :
    (c.rename f).rename g = c.rename (g.comp f) := by
  induction c <;> simp only [Command.rename, rename_comp, *] <;> rfl

theorem rename_ofStmt (s : Stmt) (f : Names) :
    (Command.ofStmt s).rename f = Command.ofStmt (f.stmt s) := by
  induction s <;> simp [Command.ofStmt, Names.stmt, Command.rename, Term.rename, Term.bind, *]

theorem source_support (s : Stmt) :
    (Command.ofStmt s).regs = s.usedRegs ∧
    (Command.ofStmt s).cells.map Cell.id = s.usedLocs ∧
    ((Command.ofStmt s).events = [] ↔ s.NoERegs) := by
  induction s <;>
    simp [Command.ofStmt, Command.regs, Command.cells, Command.events,
      Stmt.usedRegs, Stmt.usedLocs, Stmt.NoERegs, Term.regs, Term.events, Term.atoms, *]

private theorem atom_events (a : Expr) : (Term.atom a).events = a.usedERegs := by
  simp [Term.events, Term.atoms]

theorem store_atom (P : Model) (α : ThreadId) (x : Cell) (μ : Mode)
    (a : Expr) (v : Event → Value) :
    Store P α x μ (.atom a) v ↔ Write P α x.id a μ v := by
  constructor <;> intro h
  · exact ⟨h.exclusive, h.label, h.pre, h.outside, h.invariant, h.transform,
      h.termination, h.dep, (atom_events a).symm.trans h.noERegs, h.possible⟩
  · exact ⟨h.exclusive, h.label, h.pre, h.outside, h.invariant, h.transform,
      h.termination, h.dep, (atom_events a).trans h.noERegs, h.possible⟩

/-- Conservativity for each exact result, including termination and all
transformer indices. No restriction on guards or memory modes. -/
theorem result_ofStmt (α : ThreadId) (s : Stmt) (P : Model) :
    Result α (.ofStmt s) P ↔ Denotes α s P := by
  constructor
  · intro h
    induction s generalizing P with
    | skip => exact .skip h
    | assign r a => exact .assign ⟨h.2, (atom_events a).symm.trans h.1⟩
    | read => obtain ⟨_, _, rd⟩ := h; exact .read rd
    | write x μ a =>
      obtain ⟨v, wr⟩ := h
      exact .write ((store_atom P α ⟨x⟩ μ a v).mp wr)
    | fence => exact .fence h
    | ite _ _ _ ia ib =>
      obtain ⟨A, B, ha, hb, op⟩ := h
      exact .ite (ia A ha) (ib B hb) op
    | seq _ _ ia ib =>
      obtain ⟨A, B, ha, hb, op⟩ := h
      exact .seq (ia A ha) (ib B hb) op
    | par _ _ ia ib =>
      obtain ⟨A, B, ha, hb, op⟩ := h
      exact .par (ia A ha) (ib B hb) op
  · intro h
    induction h with
    | skip h | fence h => exact h
    | assign h => exact ⟨(atom_events _).trans h.noERegs, h.effect⟩
    | read h => exact ⟨_, _, h⟩
    | write h => exact ⟨_, (store_atom _ _ _ _ _ _).mpr h⟩
    | ite _ _ op ia ib | seq _ _ op ia ib | par _ _ op ia ib =>
      exact ⟨_, _, ia, ib, op⟩

theorem renamed_result (α : ThreadId) (s : Stmt) (f : Names) (P : Model) :
    Result α ((Command.ofStmt s).rename f) P ↔ Denotes α (f.stmt s) P := by
  rw [rename_ofStmt, result_ofStmt]

theorem shared_result (s : Shared) (α : ThreadId) (P : Model) :
    Result α s.command P ↔ Denotes α s.source P := by
  exact result_ofStmt α s.source P

/-! ## Effects and well-formedness -/

theorem assign_effect {α : ThreadId} {r : Reg} {t : Term} {P : Model}
    (h : Result α (.assign r t) P) :
    P.events = [] ∧ P.termination.Tautology ∧
      ∀ D p w, (P.transform D p).Holds w ↔ p.Holds (w.setReg r (t.eval w)) := by
  refine ⟨h.2.events, fun w => (h.2.termination w).mpr (holds_tt w), ?_⟩
  intro D p w
  rw [h.2.transform D p w, Formula.Holds, eval_assignPT]
  rfl

theorem store_effect {α : ThreadId} {x : Cell} {μ : Mode} {t : Term} {P : Model}
    (h : Result α (.store x μ t) P) :
    P.termination.Equiv P.enabled ∧
      ∀ D p w, (P.transform D p).Holds w ↔
        p.Holds ((w.setQ x.id (P.enabled.eval w)).setLoc x.id (t.eval w)) := by
  obtain ⟨_, wr⟩ := h
  refine ⟨wr.termination, fun D p w => ?_⟩
  rw [wr.transform D p w, Formula.Holds, eval_storePT]
  rfl

private theorem external (t : Term) (ht : t.events = []) (w : World) (e : Event) (v : Value) :
    t.eval (w.setEReg e v) = t.eval w :=
  eval_support t _ w (fun _ _ => rfl) (by simp [ht])

private theorem enabled_external (P : Model)
    (inv : ∀ e d u, ((P.pre e).substERegVal d u).Equiv (P.pre e))
    (w : World) (e : Event) (v : Value) :
    P.enabled.eval (w.setEReg e v) = P.enabled.eval w := by
  have stable (d : Event) : (P.pre d).Holds (w.setEReg e v) ↔ (P.pre d).Holds w := by
    simpa [Formula.Holds] using inv d e v w
  apply Bool.eq_iff_iff.mpr
  change P.enabled.Holds _ ↔ P.enabled.Holds _
  simp only [Model.enabled, holds_disjList, List.mem_map]
  grind

theorem result_wf {α : ThreadId} {c : Command} {P : Model} (h : Result α c P) : P.WF := by
  cases c with
  | skip => exact skip_wf h
  | fence => exact fence_wf h
  | load => obtain ⟨_, _, rd⟩ := h; exact read_wf rd
  | ite | seq | par => obtain ⟨_, _, _, _, op⟩ := h; exact op.wf
  | assign r t =>
    refine wf_update P (fun w => w.setReg r (t.eval w)) (assign_effect h).2.2
      (fun _ a => a) ?_ (fun e _ => h.2.pre e)
    intro e _ v w
    rw [external t h.1]
    rfl
  | store x μ t =>
    have run := (store_effect h).2
    obtain ⟨_, wr⟩ := h
    refine wf_update P (fun w => (w.setQ x.id (P.enabled.eval w)).setLoc x.id (t.eval w))
      run (fun _ a => a) ?_ wr.outside
    intro e _ v w
    rw [external t wr.noERegs, enabled_external P wr.invariant]
    rfl

/-! ## Concrete witnesses -/

theorem assigned_result (α : ThreadId) (r : Reg) (t : Term) (ht : t.events = []) :
    Result α (.assign r t) (assigned r t) := by
  exact ⟨ht, rfl, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem stored_result (α : ThreadId) (x : Cell) (μ : Mode) (t : Term) (e : Event) (v : Value)
    (ht : t.events = []) (hv : ∃ w, t.eval w = v) :
    Result α (.store x μ t) (stored α x μ t e v) := by
  let P := stored α x μ t e v
  have es : P.events = [e] := rfl
  have pre (d : Event) : P.pre d = if d = e then t.matchesValue v else .tt := rfl
  have enabled (w : World) : P.enabled.eval w = (t.matchesValue v).eval w := by
    simp [Model.enabled, es, pre, Formula.disjList, Formula.eval]
  change ∃ vals, Store P α x μ t vals
  refine ⟨fun _ => v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht, ?_⟩
  · simp [Exclusive, es]
  · intro d hd
    simp only [es, List.mem_singleton] at hd
    simp [P, stored, ofNamed_label, hd]
  · intro d
    simp [es, pre, Formula.Entails]
  · intro d hd
    simp only [es, List.mem_singleton] at hd
    simp [pre, hd, Formula.Equiv]
  · intro d f u w
    rw [Formula.Holds, eval_substERegVal]
    change (P.pre d).Holds (w.setEReg f u) ↔ (P.pre d).Holds w
    by_cases hit : d = e <;> simp [pre, hit, holds_matchesValue, external t ht]
  · intro D p w
    change (t.storePT x (t.matchesValue v) p).Holds w ↔ _
    simp only [Formula.Holds, eval_storePT, enabled]
  · intro w
    exact Iff.of_eq (congrArg (· = true) (enabled w).symm)
  · simp [P, stored, ofNamed_dep]
  · intro _ _
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, (holds_matchesValue t v w).mpr hw⟩

theorem stored_terminates (α : ThreadId) (x : Cell) (μ : Mode) (t : Term)
    (e : Event) (v : Value) (w : World) :
    (stored α x μ t e v).termination.Holds w ↔ t.eval w = v := by
  exact holds_matchesValue t v w

/-- A statement conditional with two local assignments has a concrete
result given by a single assignment of a symbolic value. -/
theorem conditional_result (α : ThreadId) (r : Reg) (g a b : Term)
    (hg : g.events = []) (ha : a.events = []) (hb : b.events = []) :
    Result α (.ite g (.assign r a) (.assign r b)) (assigned r (g.select a b)) := by
  have ht : (g.select a b).events = [] := by
    unfold Term.events at *
    simp [Term.select, Term.lit, Term.atoms, Expr.usedERegs, hg, ha, hb]
  refine ⟨assigned r a, assigned r b, assigned_result α r a ha, assigned_result α r b hb,
    ?_, ?_, ?_, ?_, ?_, result_wf (assigned_result α r _ ht)⟩
  · constructor <;> simp [assigned, Model.init, Model.ofNamed, Model.dep]
  · constructor <;> simp [assigned, Model.init, Model.ofNamed]
  · intro e w
    simp [ifPre, assigned, Model.init, Model.ofNamed]
  · intro D p w
    simp only [choose, holds_disj, holds_conj, holds_neg, holds_test]
    simp only [assigned, Formula.Holds, eval_assignPT, Term.select, Term.lit, Term.eval, Expr.eval]
    by_cases h : g.eval w = 0 <;> simp [h]
  · intro w
    simp [assigned, Model.init, Model.ofNamed, holds_disj, holds_conj, holds_neg]
    exact Classical.em _

/-- Prefix any suffix result by a local assignment. The witness keeps
its events and pulls back preconditions, postconditions and termination. -/
theorem prefix_assignment {α : ThreadId} {c : Command} {B : Model}
    (h : Result α c B) (r : Reg) (t : Term) (ht : t.events = []) :
    ∃ P, Result α (.seq (.assign r t) c) P ∧ P.events = B.events ∧
      (∀ e ∈ B.events, ∀ w, (P.pre e).Holds w ↔ (B.pre e).Holds (w.setReg r (t.eval w))) ∧
      (∀ D p w, (P.transform D p).Holds w ↔ (B.transform D p).Holds (w.setReg r (t.eval w))) ∧
      (∀ w, P.termination.Holds w ↔ B.termination.Holds (w.setReg r (t.eval w))) := by
  let A := assigned r t
  let P := buildSeq A B B.dep (dep_irrefl B) (dep_trans B)
  have ha : Result α (.assign r t) A := assigned_result α r t ht
  obtain ⟨empty, term, run⟩ := assign_effect ha
  have op : Seq P A B :=
    (buildSeq_iff (result_wf ha) (result_wf h) B.dep _ _).mpr (by simp [empty])
  refine ⟨P, ⟨A, B, ha, h, op⟩, rfl, ?_, ?_, ?_⟩
  · intro e he w
    rw [op.pre e w]
    simp [seqPre, empty, he, run]
  · intro D p w
    exact (op.transform D p w).trans (run D (B.transform D p) w)
  · intro w
    rw [op.termination w, seqTerm, holds_conj, run]
    simp [term w]

end Silmaril.Proofs.Semantics.PwT.Frontend
