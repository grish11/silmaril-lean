module

public import Silmaril.SSA.RALockTranslation.Growth.Defs

/-! Message preservation in Neel Krishnaswami's named machine. Extends
Silmaril's RARawTriples.history_reaches from keys to messages and registered
transfers. See NOTICES/KrishnaswamiSSA and parallel §§9.4(d,e). -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine SeparationComparison.History

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {x : A} {H J K : Hist A (Val A)}
  {c d : Tree (raLockSig A (Val A) El).R X} {w z : WStore A (Val A) × Free L}

omit [DecidableEq A] [Infinite A] in
private theorem unchanged : Grows x H H :=
  ⟨fun _ _ => rfl, fun _ _ _ e e' => by rw [e] at e'; cases e'⟩

omit [DecidableEq A] [Infinite A] in
private theorem growth_trans (h : Grows x H J) (k : Grows x J K) : Grows x H K := by
  constructor
  · intro t ht
    have he := h.1 t ht
    exact (k.1 t (he.symm ▸ ht)).trans he
  · intro t v U he hm
    by_cases hn : J.msg t = none
    · exact k.2 _ _ _ hn hm
    exact h.2 _ _ _ he ((k.1 t hn).symm.trans hm)

omit [Infinite A] in
private theorem growth_add {v : Val A} {U : View A} {t : ℕ} (ht : H.msg t = none) :
    Grows x H (H.add t (v, U.set x t)) := by
  refine ⟨fun j hj => Hist.add_msg_ne _ _ (fun e => hj (e ▸ ht)), ?_⟩
  intro j b T hj hm
  by_cases he : j = t
  · subst j
    rw [Hist.add_msg_self] at hm
    cases hm
    exact View.set_ts_self _ _ _
  rw [Hist.add_msg_ne _ _ he, hj] at hm
  cases hm

omit [Infinite A] in
private theorem grows_out {Y : Type} {k y : A} {w w' : Store A (Val A)}
    {b : Y} {f : Upd A (Val A) Y} (ho : Out k y f w b w') (hx : w.val x = some (.hist H))
    (hf : ∀ a c a' o, f a c b a' o → a ≠ .hist H ∧
      (x = y → c = .hist H → ∃ J, o = some (.hist J) ∧ Grows x H J)) :
    ∃ J, w'.val x = some (.hist J) ∧ Grows x H J := by
  obtain ⟨_, a, c, a', o, ha, hc, hu, rfl⟩ := ho
  obtain ⟨h₁, h₂⟩ := hf a c a' o hu
  have hn : x ≠ k := fun e => h₁ (Option.some.inj (ha.symm.trans (e ▸ hx)))
  rw [Store.put_val_ne _ _ hn]
  by_cases he : x = y
  · subst y
    rw [Store.put_val_self]
    exact h₂ rfl (Option.some.inj (hc.symm.trans hx))
  rw [Store.put_val_ne _ _ he]
  exact ⟨H, hx, unchanged⟩

private theorem raw_growth {w w' : Store A (Val A)} {B : Finset A}
    {c d : Tree (raSig A (Val A)).R X} (hs : (raMachine A (Val A)).Step c w B d w')
    (hx : w.val x = some (.hist H)) : ∃ J, w'.val x = some (.hist J) ∧ Grows x H J := by
  obtain ⟨⟨k, v⟩, κ, O, b, rfl, he, hm, hb, ⟨_, ht, hd⟩, hw, _⟩ := hs
  cases k with
  | read =>
    obtain ⟨l, y⟩ := v
    rw [RA.step_read] at he
    refine grows_out (relStep_mem he hm hb).2 hx ?_
    rintro _ _ _ _ ⟨_, _, _, _, rfl, rfl, _, _, _, rfl⟩
    exact ⟨(fun e => by cases e), fun _ e => ⟨H, congrArg some e, unchanged⟩⟩
  | write =>
    obtain ⟨l, y, v⟩ := v
    rw [RA.step_write] at he
    refine grows_out (relStep_mem he hm hb).2 hx ?_
    rintro _ _ _ _ ⟨_, _, _, rfl, rfl, _, hv, _, rfl⟩
    refine ⟨(fun e => by cases e), ?_⟩
    rintro rfl e
    cases e
    exact ⟨_, rfl, growth_add hv⟩
  | cas =>
    obtain ⟨l, y, v, u⟩ := v
    rw [step_cas] at he
    refine grows_out (relStep_mem he hm hb).2 hx ?_
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, rfl, _, _, hr⟩
    refine ⟨(fun e => by cases e), ?_⟩
    rintro rfl e
    cases e
    rcases hr with ⟨_, _, _, rfl⟩ | ⟨_, hv, _, _, rfl⟩
    · exact ⟨_, rfl, unchanged⟩
    · exact ⟨_, rfl, growth_add hv⟩
  | join =>
    obtain ⟨l, y⟩ := v
    rw [step_join] at he
    refine grows_out (relStep_mem he hm hb).2 hx ?_
    rintro _ _ _ _ ⟨_, _, rfl, rfl, _⟩
    exact ⟨(fun e => by cases e), fun _ e => by cases e⟩
  | alloc =>
    obtain ⟨l, v⟩ := v
    rw [RA.step_alloc] at he
    have ha := hd.mono_right (supp_subset (Tree.supports_node_act ht))
    obtain ⟨_, _, _, _, _, hn, _, rfl⟩ := newStep_mem
      (fun _ _ _ hf hc hπ => allocF_fix hf hc (smul_eq_of_fixes_supp (𝔸 := A) hπ))
      he hm hb hw (ha.mono_right (supp_val_subset_alloc l v))
    rw [Store.put_val_ne _ _ (show x ≠ b from fun e => hn (e ▸ Store.mem_supp_of_val hx))]
    exact ⟨_, hx, unchanged⟩
  | fork =>
    rw [step_fork] at he
    obtain ⟨_, _, _, _, _, hn, _, rfl⟩ := newStep_mem
      (fun _ _ _ hf hc _ => forkF_fix hf hc) he hm hb hw (Finset.disjoint_empty_right _)
    rw [Store.put_val_ne _ _ (show x ≠ b from fun e => hn (e ▸ Store.mem_supp_of_val hx))]
    exact ⟨_, hx, unchanged⟩
  | ch =>
    rw [RA.step_ch] at he
    obtain rfl := Option.some.inj he
    rcases hm with he | he <;> rw [(Prod.mk.inj (res_eq_empty he hb).1).2] <;> exact ⟨_, hx, unchanged⟩

private theorem global_growth {B : Finset A} {F : Finset L}
    (hs : (lockMachine g.locks).Step c w B d z) (ha : Acts (Registered g) c)
    (hf : w.2 = Free.some F) (hx : w.1.val.val x = some (.hist H)) :
    Acts (Registered g) d ∧ ∃ D J, z.2 = Free.some D ∧ z.1.val.val x = some (.hist J) ∧ Grows x H J := by
  obtain ⟨p, d₀⟩ := w
  obtain rfl := hf
  obtain ⟨a, κ, _, b, rfl, _, _, _, ⟨s, ht, hb⟩, _, he⟩ := id hs
  refine ⟨he ▸ ha.node.2 b, ?_⟩
  obtain ⟨N, hn⟩ := hs.stepN
  rcases hn.lock_cases with ⟨_, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨hop, _⟩
  · exact ⟨_, H, rfl, hx, unchanged⟩
  · exact ⟨_, H, rfl, hx, unchanged⟩
  cases ha.node.1 with
  | take i => exact (Option.some_ne_none _ ((dispatch g i).1.symm.trans hop)).elim
  | give i => exact (Option.some_ne_none _ ((dispatch g i).2.symm.trans hop)).elim
  | mem m =>
    obtain ⟨b', _, h⟩ := hn.change (κ' := Tree.ret)
      ⟨s, Tree.supports_op (Tree.supports_node_act ht), hb⟩
    obtain ⟨hz, hr⟩ := (memory_step g m b' z).mp h.step
    obtain ⟨J, hJ, growth⟩ := raw_growth (Step.of_sub hr) hx
    exact ⟨F, J, hz, hJ, growth⟩

/-- Every finite prefix in the original global machine retains all old
messages. Only registered transfers and ordinary RA steps are admitted. -/
theorem history_prefix (hr : (lockMachine g.locks).Reaches c w d z)
    (ha : Acts (Registered g) c) {F : Finset L} (hf : w.2 = Free.some F)
    (hx : w.1.val.val x = some (.hist H)) :
    ∃ J, z.1.val.val x = some (.hist J) ∧ Grows x H J := by
  induction hr generalizing F H with
  | refl => exact ⟨_, hx, unchanged⟩
  | step st _ ih =>
    obtain ⟨hd, _, _, hF, hJ, h⟩ := global_growth st ha hf hx
    obtain ⟨_, hK, k⟩ := ih hd hF hJ
    exact ⟨_, hK, growth_trans h k⟩

/-- The same guarantee along every interleaving, including all scheduler choices. -/
theorem scheduled_prefix {Y : Type} [Nominal A Y]
    {a : Tree (raLockSig A (Val A) El).R Y} {r : Tree (raLockSig A (Val A) El).R (X × Y)}
    {p : WStore A (Val A)} {F : Finset L} (hc : Acts (Registered g) c) (hd : Acts (Registered g) a)
    (h : (lockMachine g.locks).Reaches (g.sched.inter c a) (p, Free.some F) r z)
    (hx : p.val.val x = some (.hist H)) : ∃ J, z.1.val.val x = some (.hist J) ∧ Grows x H J := by
  exact history_prefix h (Acts.inter g.sched (.mem ⟨.ch, ()⟩) hc hd) rfl hx

omit [DecidableEq A] [Infinite A] in
/-- For the shared-history message protocol it is necessary and sufficient to
check the old invariant and the payloads inserted in previously vacant slots. -/
theorem messages_iff {P : Val A → Prop} (h : Grows x H J) :
    Messages x P J ↔ Messages x P H ∧
      (∀ t v U, H.msg t = none → J.msg t = some (v, U) → P v) := by
  constructor
  · intro hj
    refine ⟨fun t v U he => hj _ _ _ ?_, fun _ _ _ _ hm => (hj _ _ _ hm).1⟩
    rw [h.1 t (by rw [he]; exact Option.some_ne_none _), he]
  · rintro ⟨hh, hp⟩ t v U hm
    by_cases e : H.msg t = none
    · exact ⟨hp _ _ _ e hm, h.2 _ _ _ e hm⟩
    exact hh _ _ _ ((h.1 t e).symm.trans hm)

end SSA.RALockTranslation.Proofs
