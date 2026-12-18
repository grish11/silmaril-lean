module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldC.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelD.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldG
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)
open _root_.SSA.V6807f849.SC.Pool (held_sub stripTok_eq_of_disjoint stripTok_join sub_of_slot)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem proof_fog_markHeld_give {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (ha : ∀ m ∈ H, ∃ c, a.2.2.1.val m = some c ∧ c.held = false)
    (hb : ∀ m ∈ H, ∀ c, b.2.2.1.val m = some c → c.held = false) :
    Join (markHeld H a) e (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  refine part_join_iff.2 ⟨j1, j2, FMap.join_iff.2 fun m => ?_, j4⟩
  have hm3 := FMap.join_iff.1 j3 m
  show OJoin ((a.2.2.1.mapOn H fun c => c.setHeld true).val m) (e.2.2.1.val m)
    ((b.2.2.1.mapOn H fun c => c.setHeld true).val m)
  simp only [FMap.mapOn]
  by_cases hm : m ∈ H
  · rw [ite_eq_left hm, ite_eq_left hm]
    obtain ⟨c, hc, hcf⟩ := ha m hm
    rw [hc] at hm3 ⊢
    cases he : e.2.2.1.val m with
    | none =>
      rw [he] at hm3
      rw [OJoin.none_right_iff.1 hm3]
      exact OJoin.none_right _
    | some d =>
      rw [he] at hm3
      obtain ⟨k, hk, hbk⟩ := OJoin.some_some_iff.1 hm3
      rw [hbk]
      have hkf := hb m hm k hbk
      obtain ⟨h1, h2, h3, -, h5⟩ := LCell.cjoin_iff.1 hk
      have hdf : d.held = false := by
        rw [hkf, hcf] at h5
        cases hd : d.held
        · rfl
        · rw [hd] at h5; cases h5
      refine OJoin.some_iff.2 (LCell.cjoin_iff.2 ⟨h1, h2, h3, ?_, ?_⟩)
      · rintro ⟨-, hd⟩
        rw [hdf] at hd
        cases hd
      · simp
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact hm3

theorem proof_fog_shown_give {P H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (hP : Disjoint (tkn e) P) (hHP : Disjoint H P)
    (ha : ∀ m ∈ H, ∃ c, a.2.2.1.val m = some c ∧ c.held = false)
    (hb : ∀ m ∈ H, ∀ c, b.2.2.1.val m = some c → c.held = false) :
    Join (markHeld H (stripTok P a)) e (markHeld H (stripTok P b)) := by
  have h1 := stripTok_join (P := P) h
  rw [stripTok_eq_of_disjoint hP] at h1
  refine proof_fog_markHeld_give h1 (fun m hm => ?_) (fun m hm c hc => ?_)
  · have hmP : m ∉ P := Finset.disjoint_left.1 hHP hm
    obtain ⟨c, hc, hcf⟩ := ha m hm
    refine ⟨c, ?_, hcf⟩
    show (if m ∈ P then none else a.2.2.1.val m) = some c
    rw [ite_eq_right hmP, hc]
  · have hmP : m ∉ P := Finset.disjoint_left.1 hHP hm
    have hc' : (if m ∈ P then none else b.2.2.1.val m) = some c := hc
    rw [ite_eq_right hmP] at hc'
    exact hb m hm c hc'

theorem proof_fog_sub_some {a b : Part 𝔸 W Fml} (h : Sub a b) {m : 𝔸}
    (ha : (a.2.2.1.val m).isSome) : (b.2.2.1.val m).isSome := by
  obtain ⟨r, hr⟩ := h
  exact shC_join_right hr ha

theorem proof_fog_sub_unheld {a b : Part 𝔸 W Fml} (h : Sub a b) {m : 𝔸}
    (hb : ∀ c, b.2.2.1.val m = some c → c.held = false) :
    ∀ c, a.2.2.1.val m = some c → c.held = false := by
  intro c hc
  cases hch : c.held
  · rfl
  · obtain ⟨c', hc', hch'⟩ := held_sub h hc hch
    rw [hb c' hc'] at hch'
    cases hch'

theorem proof_fog_rest_share {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {H : Finset 𝔸}
    (hz : BigJoin (σ.part g) σ.slots z)
    (hsh : ∀ m ∈ H, ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val m).isSome)
    (hfree : ∀ m ∈ H, ∀ c, z.2.2.1.val m = some c → c.held = false) :
    ∃ R, BigJoin (σ.part g) (σ.slots.erase .env) R ∧ Join g R z ∧
      ∀ m ∈ H, ∃ c, R.2.2.1.val m = some c ∧ c.held = false := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env hz
  refine ⟨R, hR, hgR, fun m hm => ?_⟩
  obtain ⟨i, hi, hie, hsome⟩ := hsh m hm
  have hiR : i ∈ σ.slots.erase .env := Finset.mem_erase.2 ⟨hie, hi⟩
  have hs := proof_fog_sub_some (sub_of_slot hR hiR) hsome
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨c, hc, proof_fog_sub_unheld (Sub.of_join_right hgR) (hfree m hm) c hc⟩

end

end SSA.V76b54c82.SC.Pool
