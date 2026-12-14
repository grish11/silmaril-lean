module

public import Silmaril.Logic.PwTInstitution.Defs

public section

namespace Silmaril.Proofs.Logic.PwTInstitution

open CategoryTheory Silmaril.Semantics.PwT Silmaril.Logic.PwTInstitution
variable {S T U : Signature} {p q t : Ident → Bool}

theorem resolve_mem (f : Names p ↪ Names q) {x : Ident} (h : p x = true) :
    q (resolve f x) = true := by
  rw [resolve, dite_eq_left h]
  exact (f ⟨x, h⟩).property

theorem resolve_comp (f : Names p ↪ Names q) (g : Names q ↪ Names t)
    {x : Ident} (h : p x = true) :
    resolve (f.trans g) x = resolve g (resolve f x) := by
  simp only [resolve, dite_eq_left h, dite_eq_left (f ⟨x, h⟩).property]
  rfl

private theorem expr_regs (f : S ⟶ T) (m : Expr) :
    (renameExpr f m).usedRegs = m.usedRegs.map (resolve f.reg) := by
  cases m <;> rfl

theorem rename_regs (f : S ⟶ T) (s : Stmt) :
    (rename f s).usedRegs = s.usedRegs.map (resolve f.reg) := by
  induction s <;> simp [rename, Stmt.usedRegs, expr_regs, *]

theorem rename_locs (f : S ⟶ T) (s : Stmt) :
    (rename f s).usedLocs = s.usedLocs.map (resolve f.loc) := by
  induction s <;> simp [rename, Stmt.usedLocs, *]

theorem rename_scoped (f : S ⟶ T) {s : Stmt} (h : Scoped S s) : Scoped T (rename f s) := by
  rw [Scoped, rename_regs, rename_locs]
  constructor
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact resolve_mem f.reg (h.1 x hx)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact resolve_mem f.loc (h.2 y hy)

private theorem rename_fixed (f : S ⟶ T) (hr : ∀ r, resolve f.reg r = r)
    (hx : ∀ x, resolve f.loc x = x) (s : Stmt) : rename f s = s := by
  have hm (m : Expr) : renameExpr f m = m := by cases m <;> simp [renameExpr, hr]
  induction s <;> simp [rename, *]

theorem rename_id (S : Signature) (s : Stmt) : rename (𝟙 S) s = s := by
  apply rename_fixed
  all_goals intro x; unfold resolve; split <;> rfl

theorem rename_inclusion (S : Signature) (s : Stmt) : rename (inclusion S) s = s := by
  apply rename_fixed
  all_goals intro x; unfold resolve; split <;> rfl

theorem rename_comp (f : S ⟶ T) (g : T ⟶ U) {s : Stmt} (h : Scoped S s) :
    rename (f ≫ g) s = rename g (rename f s) := by
  have hr {r} (h : S.regs r = true) :
      resolve (f ≫ g).reg r = resolve g.reg (resolve f.reg r) := resolve_comp _ _ h
  have hx {x} (h : S.locs x = true) :
      resolve (f ≫ g).loc x = resolve g.loc (resolve f.loc x) := resolve_comp _ _ h
  have hm (m : Expr) (h : ∀ r ∈ m.usedRegs, S.regs r = true) :
      renameExpr (f ≫ g) m = renameExpr g (renameExpr f m) := by
    cases m with
    | val _ | ereg _ => rfl
    | reg r => exact congrArg Expr.reg (hr (h r (by simp [Expr.usedRegs])))
  induction s with
  | skip | fence _ => rfl
  | assign r m =>
    exact congrArg₂ Stmt.assign (hr (h.1 r (by simp [Stmt.usedRegs])))
      (hm m (fun x hmem => h.1 x (List.mem_cons_of_mem r hmem)))
  | read r x μ =>
    exact congrArg₂ (fun a b => Stmt.read a b μ)
      (hr (h.1 r (by simp [Stmt.usedRegs]))) (hx (h.2 x (by simp [Stmt.usedLocs])))
  | write x μ m =>
    exact congrArg₂ (fun a b => Stmt.write a μ b)
      (hx (h.2 x (by simp [Stmt.usedLocs]))) (hm m h.1)
  | seq a b ha hb | par a b ha hb =>
    simp only [Scoped, Stmt.usedRegs, Stmt.usedLocs, List.forall_mem_append] at h
    simp only [rename, ha ⟨h.1.1, h.2.1⟩, hb ⟨h.1.2, h.2.2⟩]
  | ite m a b ha hb =>
    simp only [Scoped, Stmt.usedRegs, Stmt.usedLocs, List.forall_mem_append] at h
    simp only [rename, hm m h.1.1.1, ha ⟨h.1.1.2, h.2.1⟩, hb ⟨h.1.2, h.2.2⟩]

end Silmaril.Proofs.Logic.PwTInstitution
