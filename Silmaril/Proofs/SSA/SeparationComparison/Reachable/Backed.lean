module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

private def ZeroAt (w : Store A V) (y : A) : Prop :=
  ∀ a c U, w.val a = some c → c.HasView U → U.ts y = 0

section Zero
variable {w : Store A V} {x y : A} {U : View A}

omit [Infinite A] [Nominal A V] in
private theorem put (z : ZeroAt w y) {q : Option (Cell A V)}
    (add : ∀ c T, q = some c → c.HasView T → T.ts y = 0) : ZeroAt (w.put x q) y := by
  intro a c T e hv
  by_cases eq : a = x
  · rw [eq, Store.put_val_self] at e
    exact add _ _ e hv
  rw [Store.put_val_ne _ _ eq] at e
  exact z _ _ _ e hv

omit [Infinite A] [Nominal A V] in
private theorem put_view (z : ZeroAt w y) (zero : U.ts y = 0) :
    ZeroAt (w.put x (some (.view U))) y :=
  put z (by rintro _ T e hv; cases e; cases hv; exact zero)

omit [Infinite A] [Nominal A V] in
private theorem add_msg (z : ZeroAt w y) {H : Hist A V} {t : ℕ} {v : V}
    (old : ∀ s b P, H.msg s = some (b, P) → P.ts y = 0) (zero : U.ts y = 0) :
    ZeroAt (w.put x (some (.hist (H.add t (v, U))))) y := by
  apply put z
  rintro _ T e hv
  cases e
  obtain ⟨s, b, m⟩ := hv
  by_cases eq : s = t
  · rw [eq, Hist.add_msg_self] at m
    cases m
    exact zero
  rw [Hist.add_msg_ne _ _ eq] at m
  exact old _ _ _ m

end Zero

variable {h k : WStore A V} {c d : Tree (raSig A V).R X} {B : Finset A}

-- A new positive coordinate can only be created by a write or successful
-- CAS to a history already present. The cases follow Krishnaswami's ra_wf_step.
private theorem zero_step {y : A} (z : ZeroAt h.val y) (no : ¬ ∃ H, h.val.val y = some (.hist H))
    (st : (raW A V).Step c h B d k) : ZeroAt k.val y := by
  obtain ⟨⟨kind, arg⟩, κ, O, b, rfl, hs, hm, sub, ⟨_, support, dis⟩, dw, _⟩ := Step.of_sub st
  have da := dis.mono_right (supp_subset (Tree.supports_node_act support))
  cases kind with
  | read =>
    obtain ⟨τ, x⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, H, t, M, rfl, rfl, _, msg, rfl, rfl⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    rw [eq]
    apply put_view (put z (fun _ _ e hv => z x _ _ (hx.trans e) hv))
    change max (U.ts y) (M.ts y) = 0
    rw [z τ _ U a rfl, z x _ M hx ⟨t, b, msg⟩, max_self]
  | write =>
    obtain ⟨τ, x, v⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, H, t, rfl, rfl, _, _, rfl, rfl⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    have ne : y ≠ x := fun e => no ⟨H, e.symm ▸ hx⟩
    have next : (U.set x t).ts y = 0 := (View.set_ts_ne _ _ ne).trans (z τ _ U a rfl)
    rw [eq]
    exact put_view (add_msg z (fun s u P m => z x _ P hx ⟨s, u, m⟩) next) next
  | cas =>
    obtain ⟨τ, x, v, v'⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, H, t, val, M, rfl, rfl, _, msg, alt⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    have merged : (U ⊔ M).ts y = 0 := by
      change max (U.ts y) (M.ts y) = 0
      rw [z τ _ U a rfl, z x _ M hx ⟨t, val, msg⟩, max_self]
    rcases alt with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · rw [eq]
      exact put_view (put z (fun _ _ e hv => z x _ _ (hx.trans e) hv)) merged
    have ne : y ≠ x := fun e => no ⟨H, e.symm ▸ hx⟩
    have next : ((U ⊔ M).set x (t+1)).ts y = 0 := (View.set_ts_ne _ _ ne).trans merged
    rw [eq]
    exact put_view (add_msg z (fun s u P m => z x _ P hx ⟨s, u, m⟩) next) next
  | join =>
    obtain ⟨τ, x⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, M, rfl, rfl, rfl, rfl⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    rw [eq]
    apply put_view (put z (by intro _ _ e; cases e))
    change max (U.ts y) (M.ts y) = 0
    rw [z τ _ U a rfl, z x _ M hx rfl, max_self]
  | ch =>
    obtain rfl := Option.some.inj hs
    rcases hm with m | m <;> rw [(Prod.mk.inj (res_eq_empty m sub).1).2] <;> exact z
  | fork =>
    obtain ⟨cell, _, key, copy, _, _, _, eq⟩ := newStep_mem
      (fun _ _ _ e fix _ => forkF_fix e fix) hs hm sub dw (Finset.disjoint_empty_right _)
    cases cell with
    | hist => cases copy
    | view U =>
      obtain rfl := Option.some.inj copy
      rw [eq]
      exact put_view z (z arg _ U key rfl)
  | alloc =>
    obtain ⟨τ, v⟩ := arg
    obtain ⟨cell, _, key, new, _, _, _, eq⟩ := newStep_mem
      (fun _ _ _ e fix fs => allocF_fix e fix (smul_eq_of_fixes_supp fs))
      hs hm sub dw (da.mono_right (supp_val_subset_alloc τ v))
    cases cell with
    | hist => cases new
    | view U =>
      obtain rfl := Option.some.inj new
      rw [eq]
      exact add_msg z (by intro _ _ _ e; cases e) (z τ _ U key rfl)

theorem backed_step (init : Backed h.val) (st : (raW A V).Step c h B d k) : Backed k.val := by
  intro a cell U hit hv y pos
  by_cases old : ∃ H, h.val.val y = some (.hist H)
  · exact history_reaches (.step st (.refl ..)) old.choose_spec
  have z : ZeroAt h.val y := fun i q T e t =>
    not_ne_iff.mp fun nz => old (init i q T e t y nz)
  exact (pos (zero_step z old st a cell U hit hv)).elim

theorem backed_reaches (init : Backed h.val) (r : (raW A V).Reaches c h d k) : Backed k.val := by
  induction r with
  | refl => exact init
  | step st _ ih => exact ih (backed_step init st)

omit [Infinite A] in
theorem backed_initial (D : Finset A) (p : Heap A) : Backed (start D p).val := by
  intro i q T e hv x nz
  suffices T = View.zero by simp [this] at nz
  by_cases hi : i ∈ D
  · simp [start, initial, hi] at e
    cases e
    exact hv
  cases hit : p.val i with
  | none => simp [start, initial, hi, hit] at e
  | some v =>
    simp [start, initial, hi, hit] at e
    cases e
    obtain ⟨t, b, m⟩ := hv
    cases t with
    | zero => exact (Prod.mk.inj (Option.some.inj m)).2.symm
    | succ => simp [Hist.add_msg, Hist.empty] at m

end SSA.SeparationComparison.Reachable.Proofs
