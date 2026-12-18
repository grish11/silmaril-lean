module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V79f482db.SC.Pool (IsTake TakeChain)
open _root_.SSA.Vcf4d4394.SC.Pool (slotOwn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_take_free_kept {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) {ℓ : 𝔸} {R : Fml}
    {q : Part 𝔸 W Fml} (h : σ₁.lk.val ℓ = some (R, .free q)) : σ₁.lk.val ℓ = σ.lk.val ℓ := by
  cases hm with
  | quiet _ => exact hl.elim
  | cont _ _ _ => exact hl.elim
  | node hE _ =>
    cases hE with
    | fork _ _ _ _ => exact hl.elim
    | stop _ _ _ _ _ _ => exact hl.elim
    | gone _ _ _ _ _ _ => exact hl.elim
    | node _ hT =>
      cases hT with
      | fork _ _ _ _ => exact hl.elim
      | stop _ _ _ _ _ _ => exact hl.elim
      | detach _ _ _ _ _ _ _ => exact hl.elim
      | newlock _ _ _ _ _ _ _ _ => exact hl.elim
      | release _ _ _ _ _ _ _ _ _ => exact hl.elim
      | acquire ℓ₀ cl r _ _ _ _ _ =>
        by_cases hn : ℓ = ℓ₀
        · subst hn
          change (σ.toTbl.lk.insert ℓ _).val ℓ = _ at h
          rw [FMap.val_insert_self] at h
          cases h
        · exact FMap.val_insert_of_ne _ hn _
      | destroy ℓ₀ R₀ r _ _ _ =>
        by_cases hn : ℓ = ℓ₀
        · subst hn
          change (σ.toTbl.lk.erase ℓ).val ℓ = _ at h
          simp at h
        · exact FMap.val_erase_of_ne _ hn
      | join _ _ _ _ _ _ => rfl

theorem proof_takeChain_free_kept {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {PL PT PL' PT' : Finset 𝔸} (h : TakeChain sem σ g PL PT σ' g' PL' PT') (ℓ : 𝔸) (R : Fml)
    (q : Part 𝔸 W Fml) (hfree : σ'.lk.val ℓ = some (R, .free q)) :
    σ.lk.val ℓ = σ'.lk.val ℓ ∧ (ℓ ∈ PL → ℓ ∈ PL') := by
  induction h with
  | nil => exact ⟨rfl, id⟩
  | cons hl hm _ hPL _ _ ih =>
    obtain ⟨h₁, hside⟩ := ih hfree
    have hk := proof_take_free_kept hl hm (h₁.trans hfree)
    exact ⟨hk.symm.trans h₁, fun hℓ => hside ((hPL ℓ).2 ⟨hℓ, hk⟩)⟩

theorem proof_s4TakeSideOk : S4TakeSideOk (𝔸 := 𝔸) (W := W) S sem :=
  fun h ℓ R q hℓ hfree => (proof_takeChain_free_kept h ℓ R q hfree).2 hℓ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
omit [DecidableEq 𝔸] in
private theorem cra_slotOwn_smul (π : FinPerm 𝔸) (i : Slot 𝔸) : slotOwn (π • i) = slotOwn i := by
  cases i <;> rfl

theorem proof_s4OwnBackOk {own : W → Finset 𝔸} : S4OwnBackOk (Y := Y) M sem own := by
  intro Z Zr _ _ E₀ _ G Rs F τz d θ pre gh x r l hat g₀ hBJ
  set σr := r.2.1 with hσr
  set gLr := (Env.liberal M sem E₀ F).part r.2.2.2.2 with hgLr
  set Gp := r.2.2.2.1 with hGp
  obtain ⟨z, hz⟩ := hat.fitR
  have hprod : BigJoin (σr.part Gp) σr.slots z := hz.prod
  obtain ⟨k, -, hk⟩ := hat.prodR.take Cfg.env_mem_slots
  have hk' : Join gLr k Gp := hk
  set own' := σr.slots.filter fun i => slotOwn i with hown'
  have hsplit : σr.slots = own' ∪ σr.slots.filter fun i => ¬ slotOwn i :=
    (Finset.filter_union_filter_not_eq _ σr.slots).symm
  rw [hsplit] at hprod
  obtain ⟨y1, -, hy1, -, -⟩ := BigJoin.split (Finset.disjoint_filter_filter_not _ _ _) hprod
  have henv : Slot.env ∈ own' := Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩
  obtain ⟨y1', hy1', hj⟩ := hy1.take henv
  have hj' : Join Gp y1' y1 := hj
  obtain ⟨y, hy, -⟩ := join_assoc (join_comm hk') hj'

  have hreal : BigJoin (σr.part gLr) own' y := by
    refine BigJoin.of_take henv ?_ hy
    refine hy1'.congr fun i hi => ?_
    have hne : i ≠ Slot.env := Finset.ne_of_mem_erase hi
    cases i with
    | env => exact absurd rfl hne
    | _ => rfl

  have hren := Cfg.prod_smul θ hreal
  have himg : own'.image (θ • ·) = (θ • σr).slots.filter fun i => slotOwn i := by
    rw [Cfg.slots_smul, Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun i _ => by rw [cra_slotOwn_smul]
  rw [himg] at hren
  have hround := hat.round
  have hslots : ((θ • σr).slots.filter fun i => slotOwn i) =
      l.2.1.slots.filter fun i => slotOwn i := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    cases i with
    | thr t =>
      simp only [Cfg.thr_mem_slots, FMap.mem_dom_iff, hround.pool t, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨b, hb⟩, h⟩; exact ⟨⟨_, b, hb, rfl⟩, h⟩
      · rintro ⟨⟨_, b, hb, -⟩, h⟩; exact ⟨⟨b, hb⟩, h⟩
    | tok t => rw [Cfg.tok_mem_slots, Cfg.tok_mem_slots, hround.tok]
    | out t =>
      simp only [Cfg.out_mem_slots, FMap.mem_dom_iff, hround.out t, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨b, hb⟩, h⟩; exact ⟨⟨_, b, hb, rfl⟩, h⟩
      · rintro ⟨⟨_, b, hb, -⟩, h⟩; exact ⟨⟨b, hb⟩, h⟩
    | lock ℓ => delta slotOwn; simp
    | ent a => delta slotOwn; simp
    | rest => simp
    | env => simp
  rw [hslots] at hren
  have hθy : BigJoin (l.2.1.part ((Env.liberal M sem E₀ F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) (θ • y) := by
    refine hren.congr fun i hi => ?_
    cases i with
    | env =>
      show θ • gLr = (Env.liberal M sem E₀ F).part x.env
      rw [hat.env]
      exact (lib_part_smul θ _).symm
    | lock ℓ => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
    | ent a => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
    | _ => exact (SSA.V4e6bef02.SC.Pool.RoundPool.part_eq hround) _ _ rfl
  obtain rfl := hBJ.func hθy
  rw [inv_smul_smul]
  exact hreal

end

end SSA.V7f394f5c.SC.Pool
