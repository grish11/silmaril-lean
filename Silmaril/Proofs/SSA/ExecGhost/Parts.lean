module

public import Silmaril.SSA.ExecGhost.Parts.Defs

/-! # Tables, finalizers and blocking for Krishnaswami's P5 correspondence -/

public section

namespace SSA.ExecGhost.Proofs

open Nom Machine Pool

variable {𝔸 W X F : Type} {S : ActSig} [DecidableEq 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {D E B : Finset 𝔸} {σ σ' : St 𝔸 S X} {w w' : W} {m : 𝔸} {z z' : Cfg 𝔸 S W F X}
private theorem waiting (h : Corr m D σ z) (hz : Settled z) (a : 𝔸) :
    σ.JoinWait a ↔ a ∈ z.th.dom ∧ a ∈ z.pool.dom := by
  rw [St.joinWait_iff, h.th]
  constructor
  · rintro ⟨ha, t, ht, hn⟩
    obtain ⟨c, p, hc, _⟩ := h.of_tree ht hn
    exact ⟨ha, FMap.mem_dom_of_eq_some hc⟩
  · rintro ⟨ha, hp⟩
    obtain ⟨⟨c, p⟩, hc⟩ := FMap.mem_dom_iff.mp hp
    obtain ⟨i, hi, eq, he⟩ := h.of_pool hc
    have hj := St.inl_mem_threads.mpr (h.th_thr ha)
    have e : i = .inl a := h.tid_inj hi hj eq
    exact ⟨ha, _, e ▸ he, hz _ _ _ hc⟩

private theorem runnableTree (h : Corr m D σ z) (hz : Settled z) (t : Thread 𝔸 S X) :
    σ.EnabledT t ↔ ¬ Ended t ∧ CanRun z t := by
  simp only [St.EnabledT, CanRun, h.lk, waiting h hz]

private theorem anyEnabled (h : Corr m D σ z) (hz : Settled z) :
    (∀ i, ¬ σ.Enabled i) ↔ ∀ a c p, z.pool.val a = some (c, p) → ¬ CanRun z (Tree.forget c) := by
  constructor
  · intro hn a c p hc hr
    obtain ⟨i, _, _, hi⟩ := h.of_pool hc
    exact hn i ⟨_, hi, (runnableTree h hz _).mpr ⟨hz _ _ _ hc, hr⟩⟩
  · rintro hn i ⟨t, ht, he⟩
    obtain ⟨c, p, hc, rfl⟩ := h.of_tree ht he.1
    exact hn _ _ _ hc ((runnableTree h hz _).mp he).2

private theorem completed (h : Corr m D σ z) (hz : Settled z) :
    (∃ x, σ.Done x) ↔ z.pool.dom = ∅ ∧ m ∈ z.out.dom := by
  constructor
  · rintro ⟨x, hx⟩
    have h0 : z.pool.dom = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      obtain ⟨⟨c, p⟩, hc⟩ := FMap.mem_dom_iff.mp ha
      obtain ⟨i, _, _, hi⟩ := h.of_pool hc
      exact hz _ _ _ hc ((St.done_iff.mp hx).2 _ _ hi)
    obtain ⟨_, hout⟩ := h.out_of_done hx h0
    exact ⟨h0, FMap.mem_dom_of_eq_some hout⟩
  · rintro ⟨h0, hm⟩
    obtain ⟨⟨x, _⟩, he⟩ := FMap.mem_dom_iff.mp hm
    exact ⟨x, h.done_of_out h0 he⟩

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem stuck_iff (h : Corr m D σ z) (hz : Settled z) :
    M.PoolStuck σ w ↔ TokenStuck M m z w := by
  unfold PoolStuck TokenStuck
  rw [completed h hz, anyEnabled h hz, and_iff_right hz]
  constructor
  · rintro (he | ⟨i, k, v, f, ht, ha⟩)
    · exact .inl he
    · obtain ⟨c, p, hc, eq⟩ := h.of_tree ht (not_ended_base k v f)
      exact .inr ⟨_, c, p, k, v, f, hc, eq.symm, ha⟩
  · rintro (he | ⟨a, c, p, k, v, f, hc, eq, ha⟩)
    · exact .inl he
    · obtain ⟨i, _, _, ht⟩ := h.of_pool hc
      exact .inr ⟨i, k, v, f, eq ▸ ht, ha⟩

variable [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 W F)} {g : Part 𝔸 W F}

/-- Settle even a partially finished pool. Each return or stop removes
one thread and takes no physical step. -/
theorem settle (h : Pool.Rel M sem m g D σ w z) :
    ∃ E z', RunG M sem g D z ∅ E z' ∧ Pool.Rel M sem m g E σ w z' ∧ Settled z' := by
  classical
  generalize he : z.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing z D with
  | ind n ih =>
    by_cases hz : Settled z
    · exact ⟨_, _, .refl _ _, h, hz⟩
    · unfold Settled at hz
      push Not at hz
      obtain ⟨t, c, p, ht, hend⟩ := hz
      obtain ⟨D', z', hs, hr, eq⟩ := h.leave ht hend
      have dec : z'.pool.dom.card < n := by
        rw [eq, FMap.dom_erase, ← he]
        exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
      obtain ⟨E, u, hu, rest⟩ := ih _ dec hr rfl
      exact ⟨E, u, by simpa using RunG.step hs hu, rest⟩

/-- Projection of any finite token run, including an unfinished one. -/
theorem forget_path (h : Pool.Rel M sem m g D σ w z) (hr : RunG M sem g D z B E z') :
    ∃ σ' w', M.PoolReaches σ w σ' w' ∧ Pool.Rel M sem m g E σ' w' z' := by
  induction hr generalizing σ w with
  | refl => exact ⟨σ, w, .refl _ _, h⟩
  | step hs _ ih =>
    rcases h.backward hs with ⟨_, h', _⟩ | ⟨s, v, e, h'⟩
    · exact ih h'
    · obtain ⟨s', v', e', h''⟩ := ih h'
      exact ⟨s', v', .step e e', h''⟩

/-- Lift a finite scheduler path. Fresh names must also avoid the
resource pool's knowledge, which may include names in formulas. -/
theorem restore_path (hE : M.Equivariant) (h : Pool.Rel M sem m g D σ w z)
    (hr : M.PoolReaches σ w σ' w') :
    ∃ π : FinPerm 𝔸, ∃ B E z', RunG M sem g D z B E z' ∧
      Pool.Rel M sem m g E (π • σ') (π • w') z' := by
  suffices go : ∀ (ρ : FinPerm 𝔸) D z, Pool.Rel M sem m g D (ρ • σ) (ρ • w) z →
      ∃ π : FinPerm 𝔸, ∃ B E z', RunG M sem g D z B E z' ∧
        Pool.Rel M sem m g E (π • σ') (π • w') z' by
    exact go 1 D z (by simpa using h)
  clear h
  induction hr with
  | refl => exact fun ρ D z h => ⟨ρ, ∅, D, z, .refl _ _, h⟩
  | @step s s' _ v v' _ B hs _ ih =>
    intro ρ D z h
    have hs₁ := hs.smul hE ρ
    obtain ⟨α, hf, hd⟩ := exists_fresh_perm (B.map ρ.toEmbedding) (supp (ρ • s) ∪ supp (ρ • v))
      D (Finset.disjoint_union_right.mpr ⟨hs₁.disjoint_st, hs₁.disjoint_w⟩)
    have es : α • (ρ • s) = ρ • s :=
      smul_eq_of_fixes_supp fun b hb => hf b (Finset.mem_union_left _ hb)
    have ev : α • (ρ • v) = ρ • v :=
      smul_eq_of_fixes_supp fun b hb => hf b (Finset.mem_union_right _ hb)
    have hs₂ := hs₁.smul hE α
    rw [es, ev, ← mul_smul, ← mul_smul] at hs₂
    obtain ⟨_, _, _, _, hp, ht, h'⟩ := h.forward hs₂ hd
    obtain ⟨π, _, E, z', tail, h''⟩ := ih (α * ρ) _ _ h'
    exact ⟨π, _, E, z', hp.trans (.step ht tail), h''⟩

theorem no_token_fault (h : Pool.Rel M sem m g D σ w z) : ¬ TokenFault M sem g D z := by
  rintro ⟨_, _, _, hr, hf⟩
  obtain ⟨_, _, _, h'⟩ := forget_path h hr
  exact h'.good.not_fault hf

/-- Resource and token erasure preserves both kinds of blocking. -/
theorem token_block_iff (hE : M.Equivariant) (h : Pool.Rel M sem m g D σ w z) :
    M.withSched.Blocked (run σ) w ↔ TokenBlock M sem g D z m := by
  rw [blocked_run_iff hE]
  constructor
  · rintro ⟨s, v, hr, hs⟩
    obtain ⟨π, _, _, _, path, h'⟩ := restore_path hE h hr
    obtain ⟨_, _, last, h'', hz⟩ := settle h'
    obtain ⟨_, hw⟩ := h''.whole
    have hb := (body_blocked_iff.mpr hs).smul (withSched_equivariant hE) π
    rw [smul_body] at hb
    exact ⟨_, _, _, _, _, path.trans last, hw,
      (stuck_iff h''.corr hz).mp (body_blocked_iff.mp hb)⟩
  · rintro ⟨_, _, _, _, _, path, fit, hs⟩
    obtain ⟨s, v, hr, h'⟩ := forget_path h path
    obtain ⟨_, he⟩ := h'.whole_eq fit
    cases congrArg Prod.fst he
    exact ⟨s, _, hr, (stuck_iff h'.corr hs.1).mpr hs⟩

end SSA.ExecGhost.Proofs
