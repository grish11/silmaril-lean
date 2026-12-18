module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (shA_part_ne_env shC_emp shC_join_left shC_join_right shC_join_split
  shC_mem_slots shC_tok_none)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_shC_fork {σ σ' : Cfg 𝔸 S W Fml X} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    (hpr : priv ⊆ priv')
    {s a : 𝔸} {c c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X}
    {p pc pp pp' hd : Part 𝔸 W Fml} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hs : σ.pool.val s = some (c, p)) (hsplit : Join pc pp p) (hj : Join pp hd pp')
    (hap : a ∉ σ.pool.dom) (hat : a ∉ σ.th.dom)
    (hpool : σ'.pool = (σ.pool.insert a (c₁, pc)).insert s (c₂, pp'))
    (hlk : σ'.lk = σ.lk) (hth : σ'.th = σ.th.insert a e) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv' g' := by
  refine shA_frame g' h (fun ℓ R r hl hp => ⟨R, r, by rw [← hlk]; exact hl, fun h => hp (hpr h)⟩) ?_
  intro ℓ R r _ _ i hi hne hc
  have hsa : s ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hs)
  by_cases his : i = .thr s
  · subst his
    rw [Cfg.part_thr_of hs] at hc
    rcases shC_join_split hsplit hc with h1 | h1
    · have e : σ'.pool.val a = some (c₁, pc) := by
        rw [hpool, FMap.val_insert_of_ne _ hsa.symm, FMap.val_insert_self]
      refine ⟨.thr a, Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some e), by simp,
        Or.inr (by intro _ _ _ h; cases h), ?_⟩
      rw [Cfg.part_thr_of e]
      exact h1
    · have e : σ'.pool.val s = some (c₂, pp') := by
        rw [hpool, FMap.val_insert_self]
      refine ⟨.thr s, Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some e), hne, Or.inl rfl, ?_⟩
      rw [Cfg.part_thr_of e]
      exact shC_join_left hj h1
  · refine ⟨i, ?_, hne, Or.inl rfl, ?_⟩
    · cases i with
      | thr t =>
        refine Cfg.thr_mem_slots.2 ?_
        rw [hpool, FMap.dom_insert, FMap.dom_insert]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Cfg.thr_mem_slots.1 hi))
      | tok t => rw [shC_tok_none] at hc; simp at hc
      | lock n => rw [Cfg.lock_mem_slots, hlk]; exact Cfg.lock_mem_slots.1 hi
      | ent b =>
        rw [Cfg.ent_mem_slots, hth, FMap.dom_insert]
        exact Finset.mem_insert_of_mem (Cfg.ent_mem_slots.1 hi)
      | out t => rw [Cfg.out_mem_slots, hout]; exact Cfg.out_mem_slots.1 hi
      | rest => exact Cfg.rest_mem_slots
      | env => exact absurd rfl hne
    · cases i with
      | thr t =>
        have hts : t ≠ s := fun e => his (by rw [e])
        have hta : t ≠ a := fun e => hap (e ▸ Cfg.thr_mem_slots.1 hi)
        have e : σ'.pool.val t = σ.pool.val t := by
          rw [hpool, FMap.val_insert_of_ne _ hts, FMap.val_insert_of_ne _ hta]
        simpa [Cfg.part, e] using hc
      | tok t => rw [shC_tok_none] at hc; simp at hc
      | lock n => simpa [Cfg.part, hlk] using hc
      | ent b =>
        have hba : b ≠ a := fun e => hat (e ▸ Cfg.ent_mem_slots.1 hi)
        have e : σ'.th.val b = σ.th.val b := by rw [hth, FMap.val_insert_of_ne _ hba]
        simpa [Cfg.part, e] using hc
      | out t => simpa [Cfg.part, hout] using hc
      | rest => simpa [Cfg.part, hrest] using hc
      | env => exact absurd rfl hne

theorem proof_shC_newlock {σ σ' : Cfg 𝔸 S W Fml X} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    (hpr : priv ⊆ priv') {s n : 𝔸} (hn : n ∈ priv') {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p' r k : Part 𝔸 W Fml} {R : Fml}
    (hs : σ.pool.val s = some (c, p)) (hj1 : Join r p₀ p) (hj2 : Join p₀ k p')
    (hnl : σ.lk.val n = none)
    (hpool : σ'.pool = σ.pool.insert s (c', p'))
    (hlk : σ'.lk = σ.lk.insert n (R, .free r)) (hth : σ'.th = σ.th) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv' g' := by
  have hfr : ∀ (ℓ : 𝔸) (R₁ : Fml) (r₁ : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R₁, .free r₁) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv :=
    fun ℓ R₁ r₁ hl hp => by
      have hℓn : ℓ ≠ n := fun e => hp (e ▸ hn)
      rw [hlk, FMap.val_insert_of_ne _ hℓn] at hl
      exact ⟨R₁, r₁, hl, fun h => hp (hpr h)⟩
  refine shA_frame g' h hfr ?_
  intro ℓ R₁ r₁ _ _ i _ hne hc
  suffices ∃ j, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
      j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv') ∧
      ((σ'.part g' j).2.2.1.val ℓ).isSome by
    obtain ⟨j, hj, hji, hcj⟩ := this
    exact ⟨j, shC_mem_slots _ _ hj hcj, hj, hji, hcj⟩
  by_cases his : i = .thr s
  · subst his
    rw [Cfg.part_thr_of hs] at hc
    rcases shC_join_split hj1 hc with h1 | h1
    · refine ⟨.lock n, by simp, Or.inr fun m _ _ e _ => by cases e; exact hn, ?_⟩
      have e : σ'.lk.val n = some (R, .free r) := by rw [hlk, FMap.val_insert_self]
      rw [Cfg.part_lock_of e]
      exact h1
    · refine ⟨.thr s, hne, Or.inl rfl, ?_⟩
      have e : σ'.pool.val s = some (c', p') := by rw [hpool, FMap.val_insert_self]
      rw [Cfg.part_thr_of e]
      exact shC_join_left hj2 h1
  · refine ⟨i, hne, Or.inl rfl, ?_⟩
    cases i with
    | thr t =>
      have hts : t ≠ s := fun e => his (by rw [e])
      have e : σ'.pool.val t = σ.pool.val t := by rw [hpool, FMap.val_insert_of_ne _ hts]
      simpa [Cfg.part, e] using hc
    | tok t => rw [shC_tok_none] at hc; simp at hc
    | lock m =>
      by_cases hmn : m = n
      · subst hmn; simp [Cfg.part, hnl, shC_emp] at hc
      · have e : σ'.lk.val m = σ.lk.val m := by rw [hlk, FMap.val_insert_of_ne _ hmn]
        simpa [Cfg.part, e] using hc
    | ent b => simpa [Cfg.part, hth] using hc
    | out t => simpa [Cfg.part, hout] using hc
    | rest => simpa [Cfg.part, hrest] using hc
    | env => exact absurd rfl hne

theorem proof_shC_release {σ σ' : Cfg 𝔸 S W Fml X} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    (hpr : priv ⊆ priv') {s n : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p₁ p' r : Part 𝔸 W Fml} {cl cl' : LCell Fml} {R : Fml}
    (hs : σ.pool.val s = some (c, p)) (hj : Join p₀ (cell W n cl) p) (hj0 : Join r p₁ p₀)
    (hj1 : Join p₁ (cell W n cl') p')
    (hnh : ∀ e, σ.lk.val n = some e → e.2.isHeld = true)
    (hpool : σ'.pool = σ.pool.insert s (c', p'))
    (hlkn : σ'.lk.val n = some (R, .free r)) (hlk : ∀ m, m ≠ n → σ'.lk.val m = σ.lk.val m)
    (hth : σ'.th = σ.th) (hout : σ'.out = σ.out) (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv' g' := by
  classical
  obtain ⟨ρ, h⟩ := h
  refine ⟨Function.update ρ n (1 + σ.lk.dom.sup ρ), ?_⟩
  have hρn : ∀ a ∈ σ.lk.dom, ρ a < Function.update ρ n (1 + σ.lk.dom.sup ρ) n := by
    intro a ha
    rw [Function.update_self]
    have := Finset.le_sup (f := ρ) ha
    omega
  intro ℓ R₁ r₁ hl hp
  suffices ∃ j, j ≠ Slot.env ∧ CpRk σ' priv' (Function.update ρ n (1 + σ.lk.dom.sup ρ)) ℓ j ∧
      ((σ'.part g' j).2.2.1.val ℓ).isSome by
    obtain ⟨j, hj, hrj, hcj⟩ := this
    exact ⟨j, shC_mem_slots _ _ hj hcj, hj, hrj, hcj⟩
  have es : σ'.pool.val s = some (c', p') := by rw [hpool, FMap.val_insert_self]
  by_cases hℓn : ℓ = n
  · subst hℓn
    refine ⟨.thr s, by simp, cpRk_of_ne (by intro _ h; cases h), ?_⟩
    rw [Cfg.part_thr_of es]
    exact shC_join_right hj1 (by simp [cell])
  have hl0 : σ.lk.val ℓ = some (R₁, .free r₁) := by rw [← hlk ℓ hℓn]; exact hl
  obtain ⟨i, -, hne, hrk, hc⟩ := h ℓ R₁ r₁ hl0 (fun h => hp (hpr h))

  have hrk' : ∀ j : Slot 𝔸, (∀ m, j = Slot.lock m → m ≠ n) → CpRk σ priv ρ ℓ j →
      CpRk σ' priv' (Function.update ρ n (1 + σ.lk.dom.sup ρ)) ℓ j := by
    intro j hjn hr m R' r' hjm hl' hm
    have hmn := hjn m hjm
    rw [Function.update_of_ne hℓn, Function.update_of_ne hmn]
    rw [hlk m hmn] at hl'
    exact hr m R' r' hjm hl' (fun h => hm (hpr h))
  by_cases his : i = .thr s
  · subst his
    rw [Cfg.part_thr_of hs] at hc
    rcases shC_join_split hj hc with h0 | h0
    · rcases shC_join_split hj0 h0 with h1 | h1
      · refine ⟨.lock n, by simp, ?_, ?_⟩
        · intro m R' r' hm _ _
          cases hm
          rw [Function.update_of_ne hℓn]
          exact hρn ℓ (FMap.mem_dom_of_eq_some hl0)
        · rw [Cfg.part_lock_of hlkn]
          exact h1
      · refine ⟨.thr s, hne, cpRk_of_ne (by intro _ h; cases h), ?_⟩
        rw [Cfg.part_thr_of es]
        exact shC_join_left hj1 h1
    · simp [cell, FMap.val_single_of_ne hℓn] at h0
  · have hin : i ≠ .lock n := by
      rintro rfl
      cases hm : σ.lk.val n with
      | none => simp [Cfg.part, hm, shC_emp] at hc
      | some e =>
        have hh := hnh e hm
        obtain ⟨R₂, e₂⟩ := e
        cases e₂ with
        | held => simp [Cfg.part, hm, LockE.part, shC_emp] at hc
        | free _ => cases hh
    refine ⟨i, hne, hrk' i (fun m hm e => hin (by rw [hm, e])) hrk, ?_⟩
    cases i with
    | thr t =>
      have hts : t ≠ s := fun e => his (by rw [e])
      have e : σ'.pool.val t = σ.pool.val t := by rw [hpool, FMap.val_insert_of_ne _ hts]
      simpa [Cfg.part, e] using hc
    | tok t => rw [shC_tok_none] at hc; simp at hc
    | lock m =>
      have hmn : m ≠ n := fun e => hin (by rw [e])
      simpa [Cfg.part, hlk m hmn] using hc
    | ent b => simpa [Cfg.part, hth] using hc
    | out t => simpa [Cfg.part, hout] using hc
    | rest => simpa [Cfg.part, hrest] using hc
    | env => exact absurd rfl hne

theorem proof_shC_setThr_free {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸} {g : Part 𝔸 W Fml}
    (g' : Part 𝔸 W Fml) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ShClause σ priv g)
    (hp : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome) :
    ShClause (σ.setThr t c p) priv g' := by
  refine shA_frame g' h (fun ℓ R r hl hp' => ⟨R, r, hl, hp'⟩) ?_
  intro ℓ R r hl hpv i hi hne hc
  rw [Cfg.slots_setThr]
  by_cases hit : i = .thr t
  · subst hit
    refine ⟨.thr t, Finset.mem_insert_self _ _, hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_self]
    exact hp ℓ R r hl hpv hc
  · refine ⟨i, Finset.mem_insert_of_mem hi, hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit]
    exact hc

theorem proof_shC_stop {σ σ' : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q Q₀ : Fml}
    (ht : σ.pool.val t = some (c, p)) (hth0 : σ.th.val t = some (Q₀, .running))
    (hpool : σ'.pool = σ.pool.erase t) (hlk : σ'.lk = σ.lk)
    (hth : σ'.th = σ.th.insert t (Q, .stopped p)) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv g' := by
  refine shA_frame g' h (fun ℓ R r hl hp => ⟨R, r, by rw [← hlk]; exact hl, hp⟩) ?_
  intro ℓ R r _ _ i _ hne hc
  suffices ∃ j, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
      j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv) ∧
      ((σ'.part g' j).2.2.1.val ℓ).isSome by
    obtain ⟨j, hj, hji, hcj⟩ := this
    exact ⟨j, shC_mem_slots _ _ hj hcj, hj, hji, hcj⟩
  have he : σ'.th.val t = some (Q, .stopped p) := by rw [hth, FMap.val_insert_self]
  cases i with
  | thr u =>
    by_cases hut : u = t
    · subst hut
      rw [Cfg.part_thr_of ht] at hc
      refine ⟨.ent u, by simp, Or.inr (by intro _ _ _ h; cases h), ?_⟩
      rw [Cfg.part_ent_of he]
      exact hc
    · have e : σ'.pool.val u = σ.pool.val u := by rw [hpool, FMap.val_erase_of_ne _ hut]
      exact ⟨.thr u, hne, Or.inl rfl, by simpa [Cfg.part, e] using hc⟩
  | tok u => rw [shC_tok_none] at hc; simp at hc
  | lock m => exact ⟨.lock m, hne, Or.inl rfl, by simpa [Cfg.part, hlk] using hc⟩
  | ent b =>
    by_cases hbt : b = t
    · subst hbt
      simp [Cfg.part, hth0, ThrE.part, shC_emp] at hc
    · have e : σ'.th.val b = σ.th.val b := by rw [hth, FMap.val_insert_of_ne _ hbt]
      exact ⟨.ent b, hne, Or.inl rfl, by simpa [Cfg.part, e] using hc⟩
  | out u => exact ⟨.out u, hne, Or.inl rfl, by simpa [Cfg.part, hout] using hc⟩
  | rest => exact ⟨.rest, hne, Or.inl rfl, by simpa [Cfg.part, hrest] using hc⟩
  | env => exact absurd rfl hne

theorem proof_shC_stopRest {σ σ' : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p r' : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hr : Join p σ.rest r')
    (hpool : σ'.pool = σ.pool.erase t) (hlk : σ'.lk = σ.lk)
    (hth : σ'.th = σ.th) (hout : σ'.out = σ.out) (hrest : σ'.rest = r') :
    ShClause σ' priv g' := by
  refine shA_frame g' h (fun ℓ R r hl hp => ⟨R, r, by rw [← hlk]; exact hl, hp⟩) ?_
  intro ℓ R r _ _ i _ hne hc
  suffices ∃ j, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
      j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv) ∧
      ((σ'.part g' j).2.2.1.val ℓ).isSome by
    obtain ⟨j, hj, hji, hcj⟩ := this
    exact ⟨j, shC_mem_slots _ _ hj hcj, hj, hji, hcj⟩
  cases i with
  | thr u =>
    by_cases hut : u = t
    · subst hut
      rw [Cfg.part_thr_of ht] at hc
      refine ⟨.rest, by simp, Or.inr (by intro _ _ _ h; cases h), ?_⟩
      show (σ'.rest.2.2.1.val ℓ).isSome
      rw [hrest]
      exact shC_join_left hr hc
    · have e : σ'.pool.val u = σ.pool.val u := by rw [hpool, FMap.val_erase_of_ne _ hut]
      exact ⟨.thr u, hne, Or.inl rfl, by simpa [Cfg.part, e] using hc⟩
  | tok u => rw [shC_tok_none] at hc; simp at hc
  | lock m => exact ⟨.lock m, hne, Or.inl rfl, by simpa [Cfg.part, hlk] using hc⟩
  | ent b => exact ⟨.ent b, hne, Or.inl rfl, by simpa [Cfg.part, hth] using hc⟩
  | out u => exact ⟨.out u, hne, Or.inl rfl, by simpa [Cfg.part, hout] using hc⟩
  | rest =>
    refine ⟨.rest, hne, Or.inl rfl, ?_⟩
    show (σ'.rest.2.2.1.val ℓ).isSome
    rw [hrest]
    exact shC_join_right hr hc
  | env => exact absurd rfl hne

end

end SSA.V7f394f5c.SC.Pool
