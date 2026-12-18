module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V35c1ddb8.SC.Pool (cells_at cells_at_of_ne)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_shD_join_left {a b c : Part 𝔸 W Fml} (h : Join a b c) {n : 𝔸}
    (ha : (a.2.2.1.val n).isSome) : (c.2.2.1.val n).isSome := by
  have k := cells_at h n
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ha
  rw [hu] at k
  cases hb : b.2.2.1.val n with
  | none => rw [hb] at k; rw [OJoin.none_right_iff.1 k]; rfl
  | some v =>
    rw [hb] at k
    obtain ⟨w, -, hw⟩ := OJoin.some_some_iff.1 k
    rw [hw]; rfl

theorem proof_shD_join_right {a b c : Part 𝔸 W Fml} (h : Join a b c) {n : 𝔸}
    (hb : (b.2.2.1.val n).isSome) : (c.2.2.1.val n).isSome :=
  proof_shD_join_left (join_comm h) hb

theorem proof_shD_cell_self {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : (p.2.2.1.val ℓ).isSome :=
  proof_shD_join_right h (by rw [show (cell W ℓ cl : Part 𝔸 W Fml).2.2.1.val ℓ = some cl from
    FMap.val_single_self ℓ cl]; rfl)

theorem proof_shD_of_join_cell {p₀ p : Part 𝔸 W Fml} {ℓ n : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) (hn : n ≠ ℓ) (hp : (p.2.2.1.val n).isSome) :
    (p₀.2.2.1.val n).isSome := by
  rwa [cells_at_of_ne h hn] at hp

theorem proof_shD_of_join_hdl {p₀ p : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (h : Join p₀ (hdl W a Q) p) (n : 𝔸) (hp : (p.2.2.1.val n).isSome) :
    (p₀.2.2.1.val n).isSome := by
  have k := cells_at h n
  have e : (hdl W a Q : Part 𝔸 W Fml).2.2.1.val n = none := rfl
  rw [e] at k
  rwa [OJoin.none_right_iff.1 k] at hp

theorem proof_shD_acq_cells {p₀ p p₁ r pa : Part 𝔸 W Fml} {ℓ : 𝔸} {cl cl' : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) p) (hj₁ : Join p₀ (cell W ℓ cl') p₁) (hj' : Join p₁ r pa)
    (m : 𝔸) (hm : (p.2.2.1.val m).isSome ∨ (r.2.2.1.val m).isSome) : (pa.2.2.1.val m).isSome := by
  rcases hm with hm | hm
  · refine proof_shD_join_left hj' ?_
    by_cases hmℓ : m = ℓ
    · subst hmℓ; exact proof_shD_cell_self hj₁
    · exact proof_shD_join_left hj₁ (proof_shD_of_join_cell hj hmℓ hm)
  · exact proof_shD_join_right hj' hm

theorem proof_shD_joinT_cells {p₀ p p' q : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ q p')
    (m : 𝔸) (hm : (p.2.2.1.val m).isSome ∨ (q.2.2.1.val m).isSome) : (p'.2.2.1.val m).isSome := by
  rcases hm with hm | hm
  · exact proof_shD_join_left hj' (proof_shD_of_join_hdl hj m hm)
  · exact proof_shD_join_right hj' hm

theorem proof_shD_des_cells {p₀ p p' r : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) p) (hj' : Join p₀ r p') (m : 𝔸) (hmℓ : m ≠ ℓ)
    (hm : (p.2.2.1.val m).isSome ∨ (r.2.2.1.val m).isSome) : (p'.2.2.1.val m).isSome := by
  rcases hm with hm | hm
  · exact proof_shD_join_left hj' (proof_shD_of_join_cell hj hmℓ hm)
  · exact proof_shD_join_right hj' hm

theorem proof_shD_priv_mono {σ : Cfg 𝔸 S W Fml X} {P P' : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) (hP : P ⊆ P') (g' : Part 𝔸 W Fml) : ShClause σ P' g' := by
  intro ℓ R r hl hp
  obtain ⟨i, hi, hne, hc⟩ := h ℓ R r hl (fun h' => hp (hP h'))
  exact ⟨i, hi, hne, by rwa [shA_part_ne_env _ g' g hne]⟩

theorem proof_shD_setRest_join {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {k r' : Part 𝔸 W Fml} (hj : Join σ.rest k r') (g' : Part 𝔸 W Fml) :
    ShClause (σ.setRest r') P g' := by
  refine shA_frame g' h (fun ℓ R r hl hp => ⟨R, r, hl, hp⟩) ?_
  intro ℓ R r _ _ i hi hne hc
  rw [Cfg.slots_setRest]
  refine ⟨i, hi, hne, ?_⟩
  rw [shA_part_ne_env _ g' g hne, Cfg.part_setRest]
  by_cases hir : i = .rest
  · subst hir
    rw [Function.update_self]
    exact proof_shD_join_left hj hc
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
    refine ⟨.thr t, Finset.mem_insert_self _ _, hne, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_self]
    exact hp ℓ R r hl hP hc
  · refine ⟨i, Finset.mem_insert_of_mem hi, hne, ?_⟩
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
    refine ⟨.thr t, Finset.mem_insert_self _ _, hte, ?_⟩
    rw [shA_part_ne_env _ g' g hte, Cfg.part_setThr, Function.update_self]
    rcases hit with rfl | rfl
    · exact hp ℓ (Or.inl hc)
    · exact hp ℓ (Or.inr hc)
  · push Not at hit
    refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi), hne, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit.1, Cfg.part_lkIns,
      Function.update_of_ne hit.2]
    exact hc

theorem proof_shD_lkDel_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {n t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, m ≠ n → ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.lock n)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.lkDel n)).setThr t c p) P g' := by
  intro ℓ R r hl hP
  have hℓ : ℓ ≠ n := fun e => by
    subst e
    have e : ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c p).lk.val ℓ = none :=
      FMap.val_erase_self _ _
    rw [e] at hl
    cases hl
  have e : ((σ.withTbl (σ.toTbl.lkDel n)).setThr t c p).lk.val ℓ = σ.lk.val ℓ :=
    FMap.val_erase_of_ne _ hℓ
  rw [e] at hl
  obtain ⟨i, hi, hne, hc⟩ := h ℓ R r hl hP
  rw [Cfg.slots_setThr, Cfg.slots_lkDel]
  by_cases hit : i = .thr t ∨ i = .lock n
  · have hte : (Slot.thr t : Slot 𝔸) ≠ Slot.env := fun e => by cases e
    refine ⟨.thr t, Finset.mem_insert_self _ _, hte, ?_⟩
    rw [shA_part_ne_env _ g' g hte, Cfg.part_setThr, Function.update_self]
    rcases hit with rfl | rfl
    · exact hp ℓ hℓ (Or.inl hc)
    · exact hp ℓ hℓ (Or.inr hc)
  · push Not at hit
    refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hit.2, hi⟩), hne, ?_⟩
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
    refine ⟨.thr t, Finset.mem_insert_self _ _, hte, ?_⟩
    rw [shA_part_ne_env _ g' g hte, Cfg.part_setThr, Function.update_self]
    rcases hit with rfl | rfl
    · exact hp ℓ (Or.inl hc)
    · exact hp ℓ (Or.inr hc)
  · push Not at hit
    refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hit.2, hi⟩), hne, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit.1, Cfg.part_thDel,
      Function.update_of_ne hit.2]
    exact hc

end

end SSA.V76b54c82.SC.Pool
