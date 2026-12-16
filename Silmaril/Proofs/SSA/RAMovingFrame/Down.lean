module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Allocate
import Silmaril.Proofs.SSA.RAMovingFrame.Read

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

private def Points (w : Store A V) (U : View A) : Prop :=
  ∀ x H v M, w.val x = some (.hist H) → H.msg (U.ts x) = some (v, M) → ∀ y, M.ts y ≤ U.ts y

section Cells

variable {w : Store A V} {U T M : View A} {H : Hist A V}

omit [Infinite A] [Nominal A V] in
private theorem pointsSup (a : Points w U) (b : Points w T) : Points w (U ⊔ T) := by
  intro x H v M key hit y
  change H.msg (max (U.ts x) (T.ts x)) = _ at hit
  change _ ≤ max (U.ts y) (T.ts y)
  rcases le_total (U.ts x) (T.ts x) with le | le
  · rw [max_eq_right le] at hit
    exact (b _ _ _ _ key hit y).trans (le_max_right ..)
  · rw [max_eq_left le] at hit
    exact (a _ _ _ _ key hit y).trans (le_max_left ..)

omit [DecidableEq A] [Infinite A] [Nominal A V] in
private theorem restrictPoints {w' : Store A V} (pts : Points w U)
    (hist : ∀ y K, w'.val y = some (.hist K) → w.val y = some (.hist K)) : Points w' U :=
  fun y K v M key hit => pts y K v M (hist y K key) hit

omit [Infinite A] [Nominal A V] in
private theorem viewPut (down : Downward w) (stamp : Stamped w) (pts : Points w U) (τ : A) :
    Downward (w.put τ (some (.view U))) ∧ Stamped (w.put τ (some (.view U))) := by
  have hist : ∀ y K, (w.put τ (some (.view U))).val y = some (.hist K) → w.val y = some (.hist K) := by
    intro y K hit
    by_cases eq : y = τ
    · subst y; rw [Store.put_val_self] at hit; cases hit
    rwa [Store.put_val_ne _ _ eq] at hit
  refine ⟨?_, fun y K t b M key hit => stamp y K t b M (hist y K key) hit⟩
  intro a c T key view
  apply restrictPoints _ hist
  by_cases eq : a = τ
  · subst a; rw [Store.put_val_self] at key; cases key; cases view; exact pts
  rw [Store.put_val_ne _ _ eq] at key
  exact down a c T key view

omit [Infinite A] [Nominal A V] in
private theorem viewDrop (down : Downward w) (stamp : Stamped w) (pts : Points w U) (τ x : A) :
    Downward ((w.put x none).put τ (some (.view U))) ∧ Stamped ((w.put x none).put τ (some (.view U))) := by
  have cell : ∀ y c, (w.put x none).val y = some c → w.val y = some c := by
    intro y c key
    by_cases eq : y = x
    · subst y; rw [Store.put_val_self] at key; cases key
    rwa [Store.put_val_ne _ _ eq] at key
  exact viewPut (fun a c M key hv => restrictPoints (down _ _ _ (cell _ _ key) hv) (fun y K => cell y _))
    (fun y K t b M key => stamp y K t b M (cell _ _ key)) (restrictPoints pts (fun y K => cell y _)) τ

omit [Infinite A] [Nominal A V] in
private theorem publish (wf : WF w) (down : Downward w) (stamp : Stamped w)
    (key : w.val x = some (.hist H)) (pts : Points w U) {t : ℕ} (le : U.ts x ≤ t)
    (free : H.msg t = none) (v : V) (τ : A) :
    let T := U.set x t
    let k := (w.put x (some (.hist (H.add t (v, T))))).put τ (some (.view T))
    Downward k ∧ Stamped k := by
  let T := U.set x t
  let K := H.add t (v, T)
  let u := w.put x (some (.hist K))
  have fresh : Points u T := by
    intro y L b M hit eq z
    by_cases same : y = x
    · subst y
      simp only [u, Store.put_val_self, Option.some.injEq, Cell.hist.injEq] at hit
      subst L
      simp only [T, K, View.set_ts_self, Hist.add_msg_self] at eq
      cases eq
      exact le_rfl
    simp only [u, Store.put_val_ne _ _ same] at hit
    simp only [T, View.set_ts_ne _ _ same] at eq
    have base := pts y L b M hit eq z
    by_cases zx : z = x
    · subst z; simpa [T] using base.trans le
    simpa [T, View.set_ts, zx] using base
  have old {a c M} (ha : w.val a = some c) (hv : c.HasView M) : Points u M := by
    intro y L b N hit eq
    by_cases same : y = x
    · subst y
      simp only [u, Store.put_val_self, Option.some.injEq, Cell.hist.injEq] at hit
      subst L
      have ne : M.ts x ≠ t := fun e => wf a c M ha hv x H key (e ▸ free)
      simp only [K, Hist.add_msg_ne _ _ ne] at eq
      exact down a c M ha hv x H b N key eq
    simp only [u, Store.put_val_ne _ _ same] at hit
    exact down a c M ha hv y L b N hit eq
  apply viewPut (w := u) _ _ fresh τ
  · intro a c M hit hv
    by_cases same : a = x
    · subst a
      simp only [u, Store.put_val_self, Option.some.injEq] at hit
      subst c
      obtain ⟨s, b, msg⟩ := hv
      by_cases eq : s = t
      · subst s
        simp only [K, Hist.add_msg_self] at msg
        cases msg
        exact fresh
      simp only [K, Hist.add_msg_ne _ _ eq] at msg
      exact old key ⟨s, b, msg⟩
    simp only [u, Store.put_val_ne _ _ same] at hit
    exact old hit hv
  · intro y L s b M hit msg
    by_cases same : y = x
    · subst y
      simp only [u, Store.put_val_self, Option.some.injEq, Cell.hist.injEq] at hit
      subst L
      by_cases eq : s = t
      · subst s; simp only [K, Hist.add_msg_self] at msg; cases msg; simp [T]
      simp only [K, Hist.add_msg_ne _ _ eq] at msg
      exact stamp _ _ _ _ _ key msg
    simp only [u, Store.put_val_ne _ _ same] at hit
    exact stamp _ _ _ _ _ hit msg

end Cells

/-- Downward closure and self-stamped messages are preserved by all
actions when the allocator respects existing views. -/
theorem downward_step (down : Downward h.val) (stamp : Stamped h.val) (ready : AllocReady c h)
    (st : (raW A V).Step c h B d k) : Downward k.val ∧ Stamped k.val := by
  obtain ⟨⟨kind, arg⟩, κ, O, b, root, hs, hm, sub, ⟨_, support, dis⟩, dw, _⟩ := Step.of_sub st
  rw [root] at support
  have da := dis.mono_right (supp_subset (Tree.supports_node_act support))
  cases kind with
  | read =>
    obtain ⟨τ, x⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, H, t, M, rfl, rfl, _, msg, rfl, rfl⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    rw [eq, sameCell hx]
    exact viewPut down stamp (pointsSup (down τ _ U a rfl) (down x _ M hx ⟨t, b, msg⟩)) τ
  | write =>
    obtain ⟨τ, x, v⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, H, t, rfl, rfl, lt, free, rfl, rfl⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    rw [eq]
    exact publish h.wf down stamp hx (down τ _ U a rfl) lt.le free v τ
  | cas =>
    obtain ⟨τ, x, v, v'⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, H, t, z, M, rfl, rfl, le, msg, alt⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    have pts := pointsSup (down τ _ U a rfl) (down x _ M hx ⟨t, z, msg⟩)
    rcases alt with ⟨_, _, rfl, rfl⟩ | ⟨_, free, _, rfl, rfl⟩
    · rw [eq, sameCell hx]
      exact viewPut down stamp pts τ
    have prior : (U ⊔ M).ts x ≤ t + 1 := by
      change max (U.ts x) (M.ts x) ≤ t + 1
      rw [stamp x H t z M hx msg, max_eq_right le]
      exact Nat.le_succ _
    rw [eq]
    exact publish h.wf down stamp hx pts prior free v' τ
  | join =>
    obtain ⟨τ, x⟩ := arg
    obtain ⟨_, _, _, _, _, a, hx, ⟨U, M, rfl, rfl, rfl, rfl⟩, eq⟩ :=
      (relStep_mem hs hm sub).2
    rw [eq]
    exact viewDrop down stamp (pointsSup (down τ _ U a rfl) (down x _ M hx rfl)) τ x
  | ch =>
    obtain rfl := Option.some.inj hs
    rcases hm with m | m <;> rw [(Prod.mk.inj (res_eq_empty m sub).1).2] <;> exact ⟨down, stamp⟩
  | fork =>
    obtain ⟨cell, _, key, change, _, _, _, eq⟩ := newStep_mem
      (fun _ _ _ e fix _ => forkF_fix e fix) hs hm sub dw (Finset.disjoint_empty_right _)
    cases cell with
    | hist => cases change
    | view U =>
      obtain rfl := Option.some.inj change
      rw [eq]
      exact viewPut down stamp (down arg _ U key rfl) b
  | alloc =>
    obtain ⟨τ, v⟩ := arg
    obtain ⟨cell, _, key, change, _, fresh, _, eq⟩ := newStep_mem
      (fun _ _ _ e fix fs => allocF_fix e fix (smul_eq_of_fixes_supp fs))
      hs hm sub dw (da.mono_right (supp_val_subset_alloc τ v))
    cases cell with
    | hist => cases change
    | view U =>
      obtain rfl := Option.some.inj change
      rw [eq]
      refine ⟨(downward_alloc_iff down key fresh v).mpr (ready τ v κ root U key), ?_⟩
      intro x H t z M hx msg
      by_cases eq : x = b
      · subst x
        rw [Store.put_val_self] at hx
        cases hx
        cases t with
        | zero => cases msg; exact hasView_ts_zero key rfl fresh
        | succ => simp [Hist.add_msg, Hist.empty] at msg
      rw [Store.put_val_ne _ _ eq] at hx
      exact stamp _ _ _ _ _ hx msg

/-- Without allocation no global dominance premise is needed, even for
an unbounded number of reads, writes, CAS, joins and forks. -/
theorem downward_reaches (down : Downward h.val) (stamp : Stamped h.val)
    (actions : Acts (fun a : (raSig A V).Act => a.kind ≠ .alloc) c)
    (r : (raW A V).Reaches c h d k) : Downward k.val ∧ Stamped k.val := by
  induction r with
  | refl => exact ⟨down, stamp⟩
  | step st _ ih =>
    obtain ⟨down', stamp'⟩ := downward_step down stamp
      (fun _ _ _ eq => ((eq ▸ actions).node.1 rfl).elim) st
    obtain ⟨a, κ, O, b, rfl, _, _, _, _, _, rfl⟩ := st
    exact ih down' stamp' (actions.node.2 b)

end Silmaril.Proofs.SSA.RAMovingFrame
