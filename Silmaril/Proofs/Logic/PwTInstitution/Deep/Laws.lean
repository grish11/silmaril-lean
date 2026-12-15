module

public import Silmaril.Logic.PwTInstitution.Deep.Defs

public section

namespace Silmaril.Proofs.Logic.PwTInstitution.Deep

open CategoryTheory Silmaril.Semantics.PwT Silmaril.Logic.PwTInstitution
open Silmaril.Logic.PwTInstitution.Deep (names)
open Frontend (Cell Command Term)

variable {S T U : Signature} {p q t : Ident → Bool}

private theorem resolve_mem (f : Names p ↪ Names q) {x} (h : p x = true) :
    q (resolve f x) = true := by
  rw [resolve, dite_eq_left h]
  exact (f ⟨x, h⟩).property

private theorem resolve_comp (f : Names p ↪ Names q) (g : Names q ↪ Names t)
    {x} (h : p x = true) : resolve (f.trans g) x = resolve g (resolve f x) := by
  simp only [resolve, dite_eq_left h, dite_eq_left (f ⟨x, h⟩).property]
  rfl

theorem names_id (S : Signature) : names (𝟙 S) = {} := by
  unfold names
  congr 1 <;> funext x <;> unfold resolve <;> split <;> rfl

theorem names_inclusion (S : Signature) : names (inclusion S) = {} := by
  unfold names
  congr 1 <;> funext x <;> unfold resolve <;> split <;> rfl

theorem rename_scoped (f : S ⟶ T) {c : Command} (h : Deep.Scoped S c) :
    Deep.Scoped T (c.rename (names f)) := by
  have hr (c : Command) : (c.rename (names f)).regs = c.regs.map (names f).reg := by
    induction c <;> simp [Command.rename, Command.regs, Frontend.rename_support, *]
  have hx (c : Command) :
      (c.rename (names f)).cells.map Cell.id = (c.cells.map Cell.id).map (names f).loc := by
    induction c <;> simp [Command.rename, Command.cells, *]
  rw [Deep.Scoped, hr, hx]
  constructor
  · intro r hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact resolve_mem f.reg (h.1 y hy)
  · intro x hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact resolve_mem f.loc (h.2 y hy)

private theorem term_comp (f : S ⟶ T) (g : T ⟶ U) (a : Term)
    (h : ∀ r ∈ a.regs, S.regs r = true) :
    a.rename (names (f ≫ g)) = (a.rename (names f)).rename (names g) := by
  induction a with
  | atom m =>
    cases m with
    | val _ | ereg _ => rfl
    | reg r =>
      exact congrArg Term.var (resolve_comp f.reg g.reg (h r (by simp [Term.regs, Term.atoms, Expr.usedRegs])))
  | ifEq a b c d ha hb hc hd =>
    simp only [Term.regs, Term.atoms, List.flatMap_append, List.forall_mem_append] at h
    simpa only [Term.rename, Term.bind, Term.ifEq.injEq] using
      And.intro (ha h.1.1.1) ⟨hb h.1.1.2, hc h.1.2, hd h.2⟩

theorem rename_comp (f : S ⟶ T) (g : T ⟶ U) {c : Command} (h : Deep.Scoped S c) :
    c.rename (names (f ≫ g)) = (c.rename (names f)).rename (names g) := by
  have hr {r} (h : S.regs r = true) :
      (names (f ≫ g)).reg r = (names g).reg ((names f).reg r) := resolve_comp _ _ h
  have hx {x} (h : S.locs x = true) :
      (names (f ≫ g)).loc x = (names g).loc ((names f).loc x) := resolve_comp _ _ h
  induction c with
  | skip | fence _ => rfl
  | assign r a =>
    simp only [Deep.Scoped, Command.regs, List.forall_mem_cons] at h
    simp only [Command.rename, hr h.1.1, term_comp f g a h.1.2]
  | load r x μ =>
    simp [Deep.Scoped, Command.regs, Command.cells] at h
    simp only [Command.rename, hr h.1, hx h.2]
  | store x μ a =>
    have loc := hx (h.2 x.id (by simp [Command.cells]))
    simp only [Command.rename, loc, term_comp f g a h.1]
  | seq a b ha hb | par a b ha hb =>
    simp only [Deep.Scoped, Command.regs, Command.cells, List.map_append, List.forall_mem_append] at h
    simp only [Command.rename, ha ⟨h.1.1, h.2.1⟩, hb ⟨h.1.2, h.2.2⟩]
  | ite m a b ha hb =>
    simp only [Deep.Scoped, Command.regs, Command.cells, List.map_append, List.forall_mem_append] at h
    simp only [Command.rename, term_comp f g m h.1.1.1, ha ⟨h.1.1.2, h.2.1⟩, hb ⟨h.1.2, h.2.2⟩]

theorem stmt_names (f : S ⟶ T) (s : Stmt) : (names f).stmt s = rename f s := by
  have hm (m : Expr) : (names f).atom m = renameExpr f m := by cases m <;> rfl
  induction s <;> simp only [Frontend.Names.stmt, rename, *] <;> rfl

theorem lower_rename (f : Frontend.Names) (a : Term) (k k' : Expr → Formula)
    (h : ∀ m, k' (f.atom m) = f.formula (k m)) :
    (a.rename f).lower k' = f.formula (a.lower k) := by
  induction a generalizing k k' with
  | atom m => exact h m
  | ifEq a b c d ha hb hc hd =>
    have guard := ha (fun x => b.lower fun y => .eqEE x y)
      (fun x => (b.rename f).lower fun y => .eqEE x y)
      (fun x => hb _ _ (fun _ => rfl))
    change (Term.ifEq (a.rename f) (b.rename f) (c.rename f) (d.rename f)).lower k' = _
    simp only [Term.lower, guard, hc k k' h, hd k k' h, Formula.conj, Frontend.Names.formula]

end Silmaril.Proofs.Logic.PwTInstitution.Deep
