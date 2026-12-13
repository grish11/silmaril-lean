module

public import Silmaril.Semantics.PwT.Substitution.Defs
public import Silmaril.Semantics.PwT.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Expression support and binding (Language.v) -/

universe u v

theorem func_list_cons {α : Type u} {β : Type v} {x : α × β} {xs : List (α × β)}
    (h : Functional (x :: xs)) : Functional xs :=
  fun hu hv => h (List.mem_cons_of_mem x hu) (List.mem_cons_of_mem x hv)

theorem Expr.used_regs_subst_reg (n : Expr) (r : Reg) (m : Expr) (s : Reg) :
    s ∈ (n.substReg r m).usedRegs ↔
      (s ∈ n.usedRegs ∧ s ≠ r) ∨ (r ∈ n.usedRegs ∧ s ∈ m.usedRegs) := by
  cases n <;> simp [Expr.substReg, Expr.usedRegs]
  rename_i t
  by_cases h : r = t <;> simp [h] <;> grind

theorem Expr.used_eregs_subst_reg (n : Expr) (r : Reg) (m : Expr) (e : Event) :
    e ∈ (n.substReg r m).usedERegs ↔
      e ∈ n.usedERegs ∨ (r ∈ n.usedRegs ∧ e ∈ m.usedERegs) := by
  cases n <;> simp [Expr.substReg, Expr.usedRegs, Expr.usedERegs]
  rename_i t
  by_cases h : r = t <;> simp [h]

theorem Expr.subst_reg_same_reg (n : Expr) (r : Reg) : n.substReg r (.reg r) = n := by
  cases n <;> simp [Expr.substReg]

theorem Expr.nin_subst_reg (n : Expr) (r : Reg) (m : Expr) (fresh : r ∉ n.usedRegs) :
    n.substReg r m = n := by
  cases n <;> simp_all [Expr.usedRegs, Expr.substReg]

theorem Expr.nin_subst_ereg (n : Expr) (e : Event) (m : Expr) (fresh : e ∉ n.usedERegs) :
    n.substEReg e m = n := by
  cases n <;> simp_all [Expr.usedERegs, Expr.substEReg]

/-- Literal substitution removes exactly the listed names from the support. -/
theorem Expr.mem_bound (m : Expr) (xs : List (Event × Value)) (e : Event) :
    e ∈ (m.substERegValList xs).usedERegs ↔ e ∈ m.usedERegs ∧ e ∉ xs.map Prod.fst := by
  have one (n : Expr) (d : Event) (v : Value) :
      e ∈ (n.substEReg d (.val v)).usedERegs ↔ e ∈ n.usedERegs ∧ e ≠ d := by
    cases n <;> simp [Expr.usedERegs, Expr.substEReg]
    rename_i f
    by_cases h : d = f <;> simp [h] <;> grind
  induction xs with
  | nil => simp [Expr.substERegValList]
  | cons x xs ih =>
    change e ∈ ((m.substERegValList xs).substEReg x.1 (.val x.2)).usedERegs ↔ _
    simp [one, ih, and_comm, and_left_comm]

theorem Expr.nin_bind (m : Expr) (xs : List (Event × Value))
    (fresh : ∀ e ∈ m.usedERegs, e ∉ xs.map Prod.fst) : m.substERegValList xs = m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (m.substERegValList xs).substEReg x.1 (.val x.2) = _
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    rw [ih (fun e he => (fresh e he).2), Expr.nin_subst_ereg m _ _ (fun h => (fresh _ h).1 rfl)]

theorem Expr.subst_ereg_val_list_ereg (e : Event) (xs : List (Event × Value)) :
    (Expr.ereg e).substERegValList xs = .ereg e ∨
      ∃ v, (e, v) ∈ xs ∧ (Expr.ereg e).substERegValList xs = .val v := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    obtain ⟨d, u⟩ := x
    have step : (Expr.ereg e).substERegValList ((d, u) :: xs) =
        ((Expr.ereg e).substERegValList xs).substEReg d (.val u) := rfl
    rw [step]
    rcases ih with h | ⟨v, hv, eq⟩
    · rw [h]
      by_cases hit : d = e
      · subst d; exact .inr ⟨u, List.mem_cons_self, by simp [Expr.substEReg]⟩
      · exact .inl (by simp [Expr.substEReg, hit])
    · exact .inr ⟨v, List.mem_cons_of_mem _ hv, by rw [eq]; rfl⟩

theorem Expr.bind_hit {xs : List (Event × Value)} (fn : Functional xs)
    {e : Event} {v : Value} (hit : (e, v) ∈ xs) : (Expr.ereg e).substERegValList xs = .val v := by
  rcases Expr.subst_ereg_val_list_ereg e xs with h | ⟨u, hu, eq⟩
  · have outside := (Expr.mem_bound (.ereg e) xs e).mp (by rw [h]; exact List.mem_cons_self)
    exact False.elim (outside.2 (List.mem_map_of_mem hit))
  · rwa [fn hu hit] at eq

/-- Binding must also act on the replacement, which can mention a read name. -/
theorem Expr.bind_substReg (n : Expr) (r : Reg) (m : Expr) (xs : List (Event × Value)) :
    (n.substReg r m).substERegValList xs =
      (n.substERegValList xs).substReg r (m.substERegValList xs) := by
  cases n with
  | val v =>
    have h := Expr.nin_bind (.val v) xs (by simp [Expr.usedERegs])
    simp [Expr.substReg, h]
  | reg t =>
    have h := Expr.nin_bind (.reg t) xs (by simp [Expr.usedERegs])
    by_cases eq : r = t <;> simp [Expr.substReg, h, eq]
  | ereg e =>
    rcases Expr.subst_ereg_val_list_ereg e xs with h | ⟨_, _, h⟩ <;> simp [Expr.substReg, h]

theorem Expr.compose_subst_ereg_val_list_subst_reg (n : Expr) (r : Reg)
    {xs : List (Event × Value)} (fn : Functional xs) {e : Event} {v : Value} (hit : (e, v) ∈ xs) :
    (n.substReg r (.ereg e)).substERegValList xs = (n.substERegValList xs).substReg r (.val v) := by
  rw [Expr.bind_substReg, Expr.bind_hit fn hit]

/-! ## Formula support and syntax (Formula.v) -/

private theorem map_comp (p : Formula) (f g : Expr → Expr) :
    (p.mapExpr f).mapExpr g = p.mapExpr (g ∘ f) := by
  induction p <;> simp [Formula.mapExpr, *]

private theorem map_id_on (p : Formula) (f : Expr → Expr)
    (eq : ∀ m ∈ p.usedExprs, f m = m) : p.mapExpr f = p := by
  induction p <;> simp_all [Formula.mapExpr, Formula.usedExprs]

/-- One map applies the list to every expression, preserving the formula tree. -/
theorem Formula.subst_ereg_val_list_alt (p : Formula) (xs : List (Event × Value)) :
    p.substERegValList xs = p.mapExpr (Expr.substERegValList xs) := by
  induction xs with
  | nil => exact (map_id_on p _ (fun _ _ => rfl)).symm
  | cons x xs ih =>
    change (p.substERegValList xs).substERegVal _ _ = _
    rw [ih, Formula.substERegVal, map_comp]
    rfl

private theorem usedExprs_map (p : Formula) (f : Expr → Expr) :
    (p.mapExpr f).usedExprs = p.usedExprs.map f := by
  induction p <;> simp [Formula.mapExpr, Formula.usedExprs, *]

theorem Formula.used_regs_subst_reg (p : Formula) (r : Reg) (m : Expr) (s : Reg) :
    s ∈ (p.substReg r m).usedRegs ↔
      (s ∈ p.usedRegs ∧ s ≠ r) ∨ (r ∈ p.usedRegs ∧ s ∈ m.usedRegs) := by
  simp only [Formula.usedRegs, Formula.substReg, usedExprs_map, List.flatMap_map,
    List.mem_flatMap, Expr.used_regs_subst_reg]
  grind

theorem Formula.used_eregs_subst_reg (p : Formula) (r : Reg) (m : Expr) (e : Event) :
    e ∈ (p.substReg r m).usedERegs ↔
      e ∈ p.usedERegs ∨ (r ∈ p.usedRegs ∧ e ∈ m.usedERegs) := by
  simp only [Formula.usedRegs, Formula.usedERegs, Formula.substReg, usedExprs_map,
    List.flatMap_map, List.mem_flatMap, Expr.used_eregs_subst_reg]
  grind

theorem Formula.subst_reg_same_reg (p : Formula) (r : Reg) : p.substReg r (.reg r) = p :=
  map_id_on p _ (fun n _ => Expr.subst_reg_same_reg n r)

theorem Formula.nin_subst_reg (p : Formula) (r : Reg) (m : Expr) (fresh : r ∉ p.usedRegs) :
    p.substReg r m = p := by
  apply map_id_on
  exact fun n hn => Expr.nin_subst_reg n r m (fun hr => fresh (List.mem_flatMap.mpr ⟨n, hn, hr⟩))

theorem Formula.mem_bound (p : Formula) (xs : List (Event × Value)) (e : Event) :
    e ∈ (p.substERegValList xs).usedERegs ↔ e ∈ p.usedERegs ∧ e ∉ xs.map Prod.fst := by
  simp only [Formula.subst_ereg_val_list_alt, Formula.usedERegs, usedExprs_map,
    List.flatMap_map, List.mem_flatMap, Expr.mem_bound]
  grind

theorem Formula.nin_subst_ereg_val_list (p : Formula) (xs : List (Event × Value))
    (fresh : ∀ e ∈ p.usedERegs, e ∉ xs.map Prod.fst) : p.substERegValList xs = p := by
  rw [Formula.subst_ereg_val_list_alt]
  apply map_id_on
  intro n hn
  exact Expr.nin_bind n xs (fun e he => fresh e (List.mem_flatMap.mpr ⟨n, hn, he⟩))

theorem Formula.bind_substReg (p : Formula) (r : Reg) (m : Expr) (xs : List (Event × Value)) :
    (p.substReg r m).substERegValList xs =
      (p.substERegValList xs).substReg r (m.substERegValList xs) := by
  simp only [Formula.substReg, Formula.subst_ereg_val_list_alt, map_comp]
  exact congrArg (fun f => p.mapExpr f) (funext fun n => Expr.bind_substReg n r m xs)

theorem Formula.subst_ereg_val_list_subst_reg_commute (p : Formula) (r : Reg) (m : Expr)
    (xs : List (Event × Value)) (fresh : ∀ e ∈ m.usedERegs, e ∉ xs.map Prod.fst) :
    (p.substReg r m).substERegValList xs = (p.substERegValList xs).substReg r m := by
  rw [Formula.bind_substReg, Expr.nin_bind m xs fresh]

theorem Formula.compose_subst_ereg_val_list_subst_reg (p : Formula) (r : Reg)
    {xs : List (Event × Value)} (fn : Functional xs) {e : Event} {v : Value} (hit : (e, v) ∈ xs) :
    (p.substReg r (.ereg e)).substERegValList xs = (p.substERegValList xs).substReg r (.val v) := by
  rw [Formula.bind_substReg, Expr.bind_hit fn hit]

/-! ## Changing the list or the postcondition -/

theorem Formula.subst_ereg_val_list_app (p : Formula) (xs ys : List (Event × Value)) :
    p.substERegValList (xs ++ ys) = (p.substERegValList ys).substERegValList xs := by
  simp [Formula.substERegValList, List.foldr_append]

/-- Extensional equality of functional lists gives syntactic equality. -/
theorem Formula.subst_ereg_val_list_eqv_func_lists (p : Formula) {xs ys : List (Event × Value)}
    (fn : Functional xs) (eq : ∀ ev, ev ∈ xs ↔ ev ∈ ys) :
    p.substERegValList xs = p.substERegValList ys := by
  have fy : Functional ys := fun hu hv => fn ((eq _).mpr hu) ((eq _).mpr hv)
  rw [Formula.subst_ereg_val_list_alt, Formula.subst_ereg_val_list_alt]
  apply congrArg (fun f => p.mapExpr f)
  funext m
  cases m with
  | ereg e =>
    by_cases hit : ∃ v, (e, v) ∈ xs
    · obtain ⟨v, hv⟩ := hit
      rw [Expr.bind_hit fn hv, Expr.bind_hit fy ((eq _).mp hv)]
    · have fresh : e ∉ xs.map Prod.fst := by simpa [List.mem_map] using hit
      have fresh' : e ∉ ys.map Prod.fst := by simpa only [List.mem_map, eq] using fresh
      rw [Expr.nin_bind _ xs (by simpa [Expr.usedERegs] using fresh),
        Expr.nin_bind _ ys (by simpa [Expr.usedERegs] using fresh')]
  | val _ | reg _ =>
    rw [Expr.nin_bind _ xs (by simp [Expr.usedERegs]), Expr.nin_bind _ ys (by simp [Expr.usedERegs])]

theorem Formula.subst_ereg_val_list_extract (p : Formula) {xs : List (Event × Value)}
    (fn : Functional xs) {e : Event} {v : Value} (hit : (e, v) ∈ xs) :
    p.substERegValList xs = (p.substERegVal e v).substERegValList xs := by
  have eq (ev : Event × Value) : ev ∈ xs ↔ ev ∈ xs ++ [(e, v)] := by
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun k => k.symm ▸ hit)⟩
  rw [Formula.subst_ereg_val_list_eqv_func_lists p fn eq, Formula.subst_ereg_val_list_app]
  rfl

theorem Formula.subst_ereg_val_list_conj (p q : Formula) (xs : List (Event × Value)) :
    (p.conj q).substERegValList xs = (p.substERegValList xs).conj (q.substERegValList xs) := by
  simp [Formula.subst_ereg_val_list_alt, Formula.conj, Formula.mapExpr]

theorem Formula.subst_ereg_val_list_impl (p q : Formula) (xs : List (Event × Value)) :
    (p.impl q).substERegValList xs = (p.substERegValList xs).impl (q.substERegValList xs) := by
  simp [Formula.subst_ereg_val_list_alt, Formula.impl, Formula.mapExpr]

theorem Formula.subst_ereg_val_list_conj_list (ps : List Formula) (xs : List (Event × Value)) :
    (Formula.conjList ps).substERegValList xs = Formula.conjList (ps.map (Formula.substERegValList xs)) := by
  induction ps with
  | nil => rw [Formula.subst_ereg_val_list_alt]; rfl
  | cons p ps ih =>
    change (p.conj (Formula.conjList ps)).substERegValList xs = _
    rw [Formula.subst_ereg_val_list_conj, ih]
    rfl

/-- Lifting equivalence or entailment needs no functionality or freshness premise. -/
theorem pt_substERegValList (xs : List (Event × Value)) : IsPT (Formula.substERegValList xs) := by
  induction xs with
  | nil => exact pt_id
  | cons x xs ih => exact pt_comp (pt_substERegVal x.1 x.2) ih

theorem Formula.entails_resp_subst_ereg_val_list {p q : Formula} (xs : List (Event × Value))
    (h : p.Entails q) : (p.substERegValList xs).Entails (q.substERegValList xs) :=
  (pt_substERegValList xs).mono h

theorem Formula.subst_ereg_val_list_more {p q : Formula} (xs : List (Event × Value))
    (h : p.Equiv q) : (p.substERegValList xs).Equiv (q.substERegValList xs) :=
  pt_respects (pt_substERegValList xs) h

end Silmaril.Proofs.Semantics.PwT
