module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyPush.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareD
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (shA_part_ne_env shD_join_left)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_shD_priv_mono {σ : Cfg 𝔸 S W Fml X} {P P' : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) (hP : P ⊆ P') (g' : Part 𝔸 W Fml) : ShClause σ P' g' := by
  obtain ⟨ρ, h⟩ := h
  refine ⟨ρ, fun ℓ R r hl hp => ?_⟩
  obtain ⟨i, hi, hne, hrk, hc⟩ := h ℓ R r hl (fun h' => hp (hP h'))
  exact ⟨i, hi, hne, cpRk_mono hrk (fun m R' r' hm hmP => ⟨R', r', hm, fun h' => hmP (hP h')⟩),
    by rwa [shA_part_ne_env _ g' g hne]⟩

theorem proof_shD_setRest_join {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {k r' : Part 𝔸 W Fml} (hj : Join σ.rest k r') (g' : Part 𝔸 W Fml) :
    ShClause (σ.setRest r') P g' := by
  refine shA_frame g' h (fun ℓ R r hl hp => ⟨R, r, hl, hp⟩) ?_
  intro ℓ R r _ _ i hi hne hc
  rw [Cfg.slots_setRest]
  refine ⟨i, hi, hne, Or.inl rfl, ?_⟩
  rw [shA_part_ne_env _ g' g hne, Cfg.part_setRest]
  by_cases hir : i = .rest
  · subst hir
    rw [Function.update_self]
    exact shD_join_left hj hc
  · rw [Function.update_of_ne hir]
    exact hc

theorem proof_shD_setThr_of {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome)
    (g' : Part 𝔸 W Fml) : ShClause (σ.setThr t c p) P g' := by
  refine shA_frame g' h (fun ℓ R r hl hp' => ⟨R, r, hl, hp'⟩) ?_
  intro ℓ R r hl hP i hi hne hc
  rw [Cfg.slots_setThr]
  by_cases hit : i = .thr t
  · subst hit
    refine ⟨.thr t, Finset.mem_insert_self _ _, hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_self]
    exact hp ℓ R r hl hP hc
  · refine ⟨i, Finset.mem_insert_of_mem hi, hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit]
    exact hc

theorem proof_shD_lkIns_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {n t : 𝔸} {R₁ : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.lock n)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.lkIns n (R₁, .held))).setThr t c p) P g' := by
  refine shA_frame g' h (fun ℓ R r hl hp' => ⟨R, r, ?_, hp'⟩) ?_
  · by_cases hℓ : ℓ = n
    · subst hℓ
      have e : ((σ.withTbl (σ.toTbl.lkIns ℓ (R₁, .held))).setThr t c p).lk.val ℓ =
          some (R₁, .held) := FMap.val_insert_self _ _ _
      rw [e] at hl
      cases hl
    · have e : ((σ.withTbl (σ.toTbl.lkIns n (R₁, .held))).setThr t c p).lk.val ℓ =
          σ.lk.val ℓ := FMap.val_insert_of_ne _ hℓ _
      rwa [e] at hl
  intro ℓ R r _ _ i hi hne hc
  rw [Cfg.slots_setThr, Cfg.slots_lkIns]
  by_cases hit : i = .thr t ∨ i = .lock n
  · have hte : (Slot.thr t : Slot 𝔸) ≠ Slot.env := fun e => by cases e
    refine ⟨.thr t, Finset.mem_insert_self _ _, hte, Or.inr (by intro _ _ _ h; cases h), ?_⟩
    rw [shA_part_ne_env _ g' g hte, Cfg.part_setThr, Function.update_self]
    rcases hit with rfl | rfl
    · exact hp ℓ (Or.inl hc)
    · exact hp ℓ (Or.inr hc)
  · push Not at hit
    refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi), hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit.1, Cfg.part_lkIns,
      Function.update_of_ne hit.2]
    exact hc

theorem proof_shD_lkDel_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {n t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, m ≠ n → ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.lock n)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.lkDel n)).setThr t c p) P g' := by
  have hfr : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml),
      ((σ.withTbl (σ.toTbl.lkDel n)).setThr t c p).lk.val ℓ = some (R, .free r) →
      ℓ ≠ n ∧ σ.lk.val ℓ = some (R, .free r) := fun ℓ R r hl => by
    have hℓ : ℓ ≠ n := fun e => by
      subst e
      have e : ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c p).lk.val ℓ = none :=
        FMap.val_erase_self _ _
      rw [e] at hl
      cases hl
    have e : ((σ.withTbl (σ.toTbl.lkDel n)).setThr t c p).lk.val ℓ = σ.lk.val ℓ :=
      FMap.val_erase_of_ne _ hℓ
    rw [e] at hl
    exact ⟨hℓ, hl⟩
  refine shA_frame g' h (fun ℓ R r hl hP => ⟨R, r, (hfr ℓ R r hl).2, hP⟩) ?_
  intro ℓ R r hl _ i hi hne hc
  have hℓ := (hfr ℓ R r hl).1
  rw [Cfg.slots_setThr, Cfg.slots_lkDel]
  by_cases hit : i = .thr t ∨ i = .lock n
  · have hte : (Slot.thr t : Slot 𝔸) ≠ Slot.env := fun e => by cases e
    refine ⟨.thr t, Finset.mem_insert_self _ _, hte, Or.inr (by intro _ _ _ h; cases h), ?_⟩
    rw [shA_part_ne_env _ g' g hte, Cfg.part_setThr, Function.update_self]
    rcases hit with rfl | rfl
    · exact hp ℓ hℓ (Or.inl hc)
    · exact hp ℓ hℓ (Or.inr hc)
  · push Not at hit
    refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hit.2, hi⟩), hne, Or.inl rfl,
      ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit.1, Cfg.part_lkDel,
      Function.update_of_ne hit.2]
    exact hc

theorem proof_shD_thDel_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {a t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.ent a)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.thDel a)).setThr t c p) P g' := by
  refine shA_frame g' h (fun ℓ R r hl hp' => ⟨R, r, hl, hp'⟩) ?_
  intro ℓ R r _ _ i hi hne hc
  rw [Cfg.slots_setThr, Cfg.slots_thDel]
  by_cases hit : i = .thr t ∨ i = .ent a
  · have hte : (Slot.thr t : Slot 𝔸) ≠ Slot.env := fun e => by cases e
    refine ⟨.thr t, Finset.mem_insert_self _ _, hte, Or.inr (by intro _ _ _ h; cases h), ?_⟩
    rw [shA_part_ne_env _ g' g hte, Cfg.part_setThr, Function.update_self]
    rcases hit with rfl | rfl
    · exact hp ℓ (Or.inl hc)
    · exact hp ℓ (Or.inr hc)
  · push Not at hit
    refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hit.2, hi⟩), hne, Or.inl rfl,
      ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit.1, Cfg.part_thDel,
      Function.update_of_ne hit.2]
    exact hc

end

end SSA.V7f394f5c.SC.Pool
