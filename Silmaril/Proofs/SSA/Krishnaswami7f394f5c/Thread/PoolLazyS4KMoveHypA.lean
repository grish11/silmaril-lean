module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHypA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveHypA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (Proph.fix tkn_smul)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (cell_held_of_join)
open _root_.SSA.V76b54c82.SC.Pool (mh_roundPool_part mh_slotOwn_smul)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain.nil slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_mh_tkn_cell {p p₀ : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : ℓ ∈ p.2.2.1.dom := by
  obtain ⟨c, hc, -⟩ := cell_held_of_join h
  exact FMap.mem_dom_of_eq_some hc

theorem proof_mh_eact_acquire {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.acquire n r) T' g') :
    n ∈ g.2.2.1.dom ∧ ∃ R, T.lk.val n = some (R, .free r) := by
  cases h with
  | node _ hT =>
    cases hT with
    | acquire _ _ _ _ hj hlk _ _ => exact ⟨proof_mh_tkn_cell hj, _, hlk⟩

theorem proof_mh_eact_destroy {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.destroy n r) T' g') :
    n ∈ g.2.2.1.dom ∧ ∃ R, T.lk.val n = some (R, .free r) := by
  cases h with
  | node _ hT =>
    cases hT with
    | destroy _ R _ hj hlk _ => exact ⟨proof_mh_tkn_cell hj, R, hlk⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_mh_ownProd (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    ∃ g₀, BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀ := by
  set σr := r.2.1 with hσr
  set gLr := (Env.liberal M sem E F).part r.2.2.2.2 with hgLr
  set Gp := r.2.2.2.1 with hGp
  obtain ⟨z, hz⟩ := hat.fitR
  have hprod : BigJoin (σr.part Gp) σr.slots z := hz.prod
  obtain ⟨k, -, hk⟩ := hat.prodR.take Cfg.env_mem_slots
  have hk' : Join gLr k Gp := hk
  set own' := σr.slots.filter fun i => slotOwn i with hown'
  have hsplit : σr.slots = own' ∪ σr.slots.filter fun i => ¬ slotOwn i :=
    (Finset.filter_union_filter_not_eq _ _).symm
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
    exact Finset.filter_congr fun i _ => by rw [mh_slotOwn_smul]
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
    | tok t =>
      simp only [Cfg.tok_mem_slots, hround.tok]
      exact Iff.rfl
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
  refine ⟨θ • y, hren.congr fun i hi => ?_⟩
  cases i with
  | env =>
    show θ • gLr = (Env.liberal M sem E F).part x.env
    rw [hat.env]
    exact (lib_part_smul (M := M) (sem := sem) (F := F) θ _).symm
  | lock ℓ => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
  | ent a => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
  | thr t => exact mh_roundPool_part hround _ _ (.thr t) rfl (by simp)
  | tok t => exact mh_roundPool_part hround _ _ (.tok t) rfl (by simp)
  | out t => exact mh_roundPool_part hround _ _ (.out t) rfl (by simp)
  | rest => exact mh_roundPool_part hround _ _ .rest rfl (by simp)

theorem proof_mh_noExp_lib (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hne : NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x)
    {ℓ : 𝔸} (hℓ : ℓ ∈ x.pool.lk.dom \ x.priv)
    (hfree : ∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) :
    bdPerm pre ℓ ∉ ((Env.liberal M sem E F).part x.env).2.2.1.dom := by
  intro hmem
  obtain ⟨g₀, hg₀⟩ := proof_mh_ownProd hat
  refine hne g₀ g₀ l.2.1 hg₀ RawChain.nil ℓ hℓ hfree ?_
  have henv : Slot.env ∈ l.2.1.slots.filter fun i => slotOwn i :=
    Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩
  obtain ⟨r₀, -, hj⟩ := hg₀.take henv
  have hj' : Join ((Env.liberal M sem E F).part x.env) r₀ g₀ := hj
  rw [FMap.join_dom (part_join_iff.1 hj').2.2.1]
  exact Finset.mem_union_left _ hmem

theorem proof_mh_real_free (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : x.pool.lk.val ℓ = some e)
    (hfe : e.2.isHeld = false) :
    ∃ e' : Fml × LockE (Part 𝔸 W Fml),
      r.2.1.lk.val (θ⁻¹ (bdPerm pre ℓ)) = some e' ∧ e'.2.isHeld = false := by
  set m := bdPerm pre ℓ with hm
  have hθn : θ (θ⁻¹ m) = m := FinPerm.apply_inv_self θ m
  have h1 := hat.tbl.lk m
  have h2 : (bdPerm pre • x.pool).lk.val m = some (bdPerm pre • e) :=
    FMap.smul_val_of_some (bdPerm pre) he
  have h3 : (bdPerm pre • e).2.isHeld = false := by
    obtain ⟨R, le⟩ := e
    cases le with
    | free p => rfl
    | held => exact absurd hfe (by simp [LockE.isHeld])
  rw [h2] at h1
  simp only [h3, or_true, ite_true] at h1
  have h4 : (θ • r.2.1).lk.val m = some (bdPerm pre • e) := h1
  rw [← hθn, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at h4
  obtain ⟨e', he', hee⟩ := Option.map_eq_some_iff.1 h4
  refine ⟨e', he', ?_⟩
  have := congrArg (fun e : Fml × LockE (Part 𝔸 W Fml) => e.2.isHeld) hee
  obtain ⟨R', le'⟩ := e'
  cases le' with
  | free p => rfl
  | held =>
    have h5 : (θ • ((R', LockE.held) : Fml × LockE (Part 𝔸 W Fml))).2.isHeld = true := rfl
    rw [h5, h3] at this
    exact absurd this (by simp)

theorem proof_mh_priv_fix (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    (ha : a ∈ x.priv) : bdPerm pre a = a := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx] at ha
    simp [LzSt.start] at ha
  · exact Proph.fix hat.proph (hB.seenPriv ha) (Finset.disjoint_left.1 hB.privWait ha)

theorem proof_mh_lib_tkn (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (h : n ∈ tkn ((Env.liberal M sem E F).part r.2.2.2.2)) :
    θ n ∈ tkn ((Env.liberal M sem E F).part x.env) := by
  rw [hat.env]
  erw [lib_part_smul (M := M) (sem := sem) (F := F) θ r.2.2.2.2]
  rw [tkn_smul]
  exact Finset.mem_map_of_mem _ h

theorem proof_mh_lib_cell (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (h : n ∈ ((Env.liberal M sem E F).part r.2.2.2.2).2.2.1.dom) :
    θ n ∈ ((Env.liberal M sem E F).part x.env).2.2.1.dom := by
  rw [hat.env]
  erw [lib_part_smul (M := M) (sem := sem) (F := F) θ r.2.2.2.2]
  exact Finset.mem_map_of_mem _ h

end

end SSA.V7f394f5c.SC.Pool
