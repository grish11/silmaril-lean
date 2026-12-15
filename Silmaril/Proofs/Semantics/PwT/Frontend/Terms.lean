module

public import Silmaril.Semantics.PwT.Frontend.Terms.Defs
public import Silmaril.Semantics.PwT.Formula.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Frontend
open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Frontend

theorem atom_pull (f : Names) (w : World) (a : Expr) :
    (f.atom a).eval w = a.eval (f.pull w) := by
  cases a <;> rfl

theorem formula_pull (f : Names) (w : World) (p : Formula) :
    (f.formula p).eval w = p.eval (f.pull w) := by
  induction p <;> simp only [Names.formula, Formula.eval, atom_pull, *] <;> rfl

theorem formula_comp (g f : Names) (p : Formula) :
    g.formula (f.formula p) = (g.comp f).formula p := by
  have h (a : Expr) : g.atom (f.atom a) = (g.comp f).atom a := by cases a <;> rfl
  induction p <;> simp only [Names.formula, *] <;> rfl

theorem formula_id (p : Formula) : ({} : Names).formula p = p := by
  have h (a : Expr) : ({} : Names).atom a = a := by cases a <;> rfl
  induction p <;> simp [Names.formula, *]

theorem atoms_bind (t : Term) (σ : Expr → Term) :
    (t.bind σ).atoms = t.atoms.flatMap (fun a => (σ a).atoms) := by
  induction t <;> simp [Term.bind, Term.atoms, List.flatMap_append, *]

theorem rename_id (t : Term) : t.rename {} = t := by
  have h (a : Expr) : ({} : Names).atom a = a := by cases a <;> rfl
  unfold Term.rename
  induction t <;> simp [Term.bind, *]

theorem rename_comp (t : Term) (g f : Names) :
    (t.rename f).rename g = t.rename (g.comp f) := by
  have h (a : Expr) : g.atom (f.atom a) = (g.comp f).atom a := by cases a <;> rfl
  unfold Term.rename
  induction t <;> simp [Term.bind, *]

theorem rename_support (t : Term) (f : Names) :
    (t.rename f).regs = t.regs.map f.reg ∧ (t.rename f).events = t.events.map f.event := by
  unfold Term.rename Term.regs Term.events
  induction t with
  | atom a => cases a <;> exact ⟨rfl, rfl⟩
  | ifEq => simp [Term.bind, Term.atoms, *]

theorem rename_substReg (t m : Term) (f : Names) (r : Reg) (inj : Function.Injective f.reg) :
    (t.substReg r m).rename f = (t.rename f).substReg (f.reg r) (m.rename f) := by
  unfold Term.rename Term.substReg
  induction t with
  | atom a =>
    cases a with
    | reg s => by_cases h : s = r <;> simp [Term.bind, Names.atom, inj.eq_iff, h]
    | val _ | ereg _ => rfl
  | ifEq => simp only [Term.bind, *]

theorem rename_substEvent (t m : Term) (f : Names) (e : Event) (inj : Function.Injective f.event) :
    (t.substEvent e m).rename f = (t.rename f).substEvent (f.event e) (m.rename f) := by
  unfold Term.rename Term.substEvent
  induction t with
  | atom a =>
    cases a with
    | ereg d => by_cases h : d = e <;> simp [Term.bind, Names.atom, inj.eq_iff, h]
    | val _ | reg _ => rfl
  | ifEq => simp only [Term.bind, *]

theorem eval_bind (t : Term) (σ : Expr → Term) (w u : World)
    (h : ∀ a, (σ a).eval w = a.eval u) : (t.bind σ).eval w = t.eval u := by
  induction t <;> simp only [Term.bind, Term.eval, *]

theorem eval_rename (t : Term) (f : Names) (w : World) :
    (t.rename f).eval w = t.eval (f.pull w) := by
  exact eval_bind t _ w _ (atom_pull f w)

theorem eval_substReg (t m : Term) (r : Reg) (w : World) :
    (t.substReg r m).eval w = t.eval (w.setReg r (m.eval w)) := by
  apply eval_bind
  intro a
  cases a with
  | reg s => by_cases h : r = s <;> simp [h, eq_comm, Term.eval, Expr.eval, World.setReg]
  | val _ | ereg _ => rfl

theorem eval_substEvent (t m : Term) (e : Event) (w : World) :
    (t.substEvent e m).eval w = t.eval (w.setEReg e (m.eval w)) := by
  apply eval_bind
  intro a
  cases a with
  | ereg d => by_cases h : e = d <;> simp [h, eq_comm, Term.eval, Expr.eval, World.setEReg]
  | val _ | reg _ => rfl

private theorem eval_atoms (t : Term) (w u : World)
    (h : ∀ a ∈ t.atoms, a.eval w = a.eval u) : t.eval w = t.eval u := by
  induction t with
  | atom a => exact h a (by simp [Term.atoms])
  | ifEq a b c d ia ib ic id =>
    simp only [Term.atoms, List.mem_append] at h
    simp only [Term.eval]
    rw [ia, ib, ic, id] <;> grind

theorem eval_support (t : Term) (w u : World)
    (hr : ∀ r ∈ t.regs, w.reg r = u.reg r)
    (he : ∀ e ∈ t.events, w.ereg e = u.ereg e) : t.eval w = t.eval u := by
  apply eval_atoms
  intro a ha
  cases a with
  | val _ => rfl
  | reg r => exact hr r (List.mem_flatMap.mpr ⟨.reg r, ha, List.mem_cons_self⟩)
  | ereg e => exact he e (List.mem_flatMap.mpr ⟨.ereg e, ha, List.mem_cons_self⟩)

/-- At each world, an atom context depending only on its argument's value
lifts to the same function on evaluated trees. -/
theorem eval_lower (t : Term) (w : World) (k : Expr → Formula) (F : Value → Bool)
    (h : ∀ a, (k a).eval w = F (a.eval w)) : (t.lower k).eval w = F (t.eval w) := by
  induction t generalizing k F with
  | atom a => exact h a
  | ifEq a b c d ia ib ic id =>
    have guard : (a.lower fun x => b.lower fun y => .eqEE x y).eval w =
        (a.eval w == b.eval w) :=
      ia _ (fun v => v == b.eval w) fun x => ib _ (fun v => x.eval w == v) fun _ => rfl
    simp only [Term.lower, Term.eval, Formula.conj, Formula.eval, guard, ic k F h, id k F h]
    cases same : (a.eval w == b.eval w) <;> simp_all

theorem holds_test (t : Term) (w : World) : t.test.Holds w ↔ t.eval w ≠ 0 := by
  unfold Term.test Formula.Holds
  rw [eval_lower t w _ (fun v => !(v == 0)) (fun _ => rfl)]
  simp

theorem holds_matchesValue (t : Term) (v : Value) (w : World) :
    (t.matchesValue v).Holds w ↔ t.eval w = v := by
  unfold Term.matchesValue Formula.Holds
  rw [eval_lower t w _ (· == v) (fun _ => rfl)]
  simp

theorem eval_assignPT (r : Reg) (t : Term) (p : Formula) (w : World) :
    (t.assignPT r p).eval w = p.eval (w.setReg r (t.eval w)) := by
  exact eval_lower t w _ (fun v => p.eval (w.setReg r v))
    (fun a => Silmaril.Semantics.PwT.eval_substReg w p r a)

theorem eval_storePT (x : Cell) (t : Term) (enabled p : Formula) (w : World) :
    (t.storePT x enabled p).eval w =
      p.eval ((w.setQ x.id (enabled.eval w)).setLoc x.id (t.eval w)) := by
  apply eval_lower t w _ (fun v => p.eval ((w.setQ x.id (enabled.eval w)).setLoc x.id v))
  intro a
  have h : a.eval (w.setQ x.id (enabled.eval w)) = a.eval w := by cases a <;> rfl
  simp [writePT, h]

/-- Substitution in a deep test agrees with the assignment transformer
on its compiled formula, even for RHSs that read the destination. -/
theorem assignPT_test (r : Reg) (rhs test : Term) :
    (rhs.assignPT r test.test).Equiv (test.substReg r rhs).test := by
  intro w
  rw [Formula.Holds, eval_assignPT]
  change test.test.Holds _ ↔ _
  rw [holds_test, holds_test, eval_substReg]

/-! ## Renaming effects -/

theorem test_rename (f : Names) (t : Term) :
    (t.rename f).test.Equiv (f.formula t.test) := by
  intro w
  rw [holds_test, eval_rename, Formula.Holds, formula_pull]
  exact (holds_test _ _).symm

theorem assignPT_rename (f : Names) (inj : Function.Injective f.reg)
    (r : Reg) (t : Term) (p : Formula) :
    ((t.rename f).assignPT (f.reg r) (f.formula p)).Equiv (f.formula (t.assignPT r p)) := by
  intro w
  have upd (v : Value) : f.pull (w.setReg (f.reg r) v) = (f.pull w).setReg r v := by
    simp [Names.pull, World.setReg, Function.comp_def, inj.eq_iff]
  simp [Formula.Holds, eval_assignPT, formula_pull, eval_rename, upd]

theorem storePT_rename (f : Names) (inj : Function.Injective f.loc)
    (x : Cell) (t : Term) (en p : Formula) :
    ((t.rename f).storePT ⟨f.loc x.id⟩ (f.formula en) (f.formula p)).Equiv
      (f.formula (t.storePT x en p)) := by
  intro w
  have upd (v : Value) (b : Bool) :
      f.pull ((w.setQ (f.loc x.id) b).setLoc (f.loc x.id) v) =
        ((f.pull w).setQ x.id b).setLoc x.id v := by
    simp [Names.pull, World.setQ, World.setLoc, Function.comp_def, inj.eq_iff]
  simp [Formula.Holds, eval_storePT, formula_pull, eval_rename, upd]

/-! ## Byte arithmetic -/

private theorem eval_byteCases (t : Term) (k : UInt8) (outside : Term) (w : World) (n : Nat) :
    (t.byteCases k outside n).eval w =
      if t.eval w < n then (UInt8.ofNat (t.eval w) + k).toNat else outside.eval w := by
  induction n with
  | zero => simp [Term.byteCases]
  | succ n ih =>
    simp only [Term.byteCases, Term.eval, Term.lit, Term.byte, Expr.eval, ih]
    split <;> grind

theorem eval_byteAdd (t : Term) (k : UInt8) (outside : Term) (w : World) :
    (t.byteAdd k outside).eval w =
      if t.eval w < 256 then (UInt8.ofNat (t.eval w) + k).toNat else outside.eval w := by
  exact eval_byteCases t k outside w 256

theorem events_byteAdd (t : Term) (k : UInt8) (outside : Term)
    (ht : t.events = []) (ho : outside.events = []) : (t.byteAdd k outside).events = [] := by
  suffices ∀ n, (t.byteCases k outside n).events = [] from this 256
  intro n
  induction n with
  | zero => exact ho
  | succ n ih =>
    unfold Term.events at *
    simp [Term.byteCases, Term.atoms, Term.byte, Term.lit, Expr.usedERegs, ht, ih]

end Silmaril.Proofs.Semantics.PwT.Frontend
