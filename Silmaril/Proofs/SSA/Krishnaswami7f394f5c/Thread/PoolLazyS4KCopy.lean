module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCopy
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (cell_held_of_join)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain.nil slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

private theorem mem_cell_of_join {p p₀ : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : ℓ ∈ p.2.2.1.dom := by
  obtain ⟨c, hc, -⟩ := cell_held_of_join h
  exact FMap.mem_dom_of_eq_some hc

private theorem cell_subset_of_join {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    a.2.2.1.dom ⊆ c.2.2.1.dom := by
  rw [FMap.join_dom (part_join_iff.1 h).2.2.1]
  exact Finset.subset_union_left

theorem proof_tact_lk_cases {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (n : 𝔸) :
    T'.lk.val n = T.lk.val n ∨ T.lk.val n = none ∨ n ∈ p.2.2.1.dom := by
  cases h with
  | fork => exact Or.inl rfl
  | stop => exact Or.inl rfl
  | join => exact Or.inl rfl
  | detach => exact Or.inl rfl
  | newlock ℓ R pR _ hnone _ _ _ =>
    by_cases hn : n = ℓ
    · subst hn
      exact Or.inr (Or.inl hnone)
    · exact Or.inl (FMap.val_insert_of_ne _ hn _)
  | acquire ℓ cl r _ hj _ _ _ =>
    by_cases hn : n = ℓ
    · subst hn
      exact Or.inr (Or.inr (mem_cell_of_join hj))
    · exact Or.inl (FMap.val_insert_of_ne _ hn _)
  | release ℓ cl pR _ hj _ _ _ _ =>
    by_cases hn : n = ℓ
    · subst hn
      exact Or.inr (Or.inr (mem_cell_of_join hj))
    · exact Or.inl (FMap.val_insert_of_ne _ hn _)
  | destroy ℓ R r hj _ _ =>
    by_cases hn : n = ℓ
    · subst hn
      exact Or.inr (Or.inr (mem_cell_of_join hj))
    · exact Or.inl (FMap.val_erase_of_ne _ hn)

theorem proof_step_lk_cases {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (n : 𝔸) :
    σ'.lk.val n = σ.lk.val n ∨ σ.lk.val n = none ∨
      ∃ c p, σ.pool.val s = some (c, p) ∧ n ∈ p.2.2.1.dom := by
  cases h with
  | base => exact Or.inl rfl
  | fork _ _ _ _ _ _ hT _ _ =>
    rcases proof_tact_lk_cases hT n with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · cases hT; exact Or.inl rfl
  | stop => exact Or.inl rfl
  | stopRest => exact Or.inl rfl
  | ret => exact Or.inl rfl
  | join ht hT | detach ht hT | newlock ht hT | acquire ht hT | release ht hT | destroy ht hT =>
    rcases proof_tact_lk_cases hT n with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨_, _, ht, h⟩)

omit [Infinite 𝔸] in
omit [DecidableEq 𝔸] in
private theorem slotOwn_smul (π : FinPerm 𝔸) (i : Slot 𝔸) : slotOwn (π • i) = slotOwn i := by
  cases i <;> rfl

theorem FwdAtW.proof_ownProd {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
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
    exact Finset.filter_congr fun i _ => by rw [slotOwn_smul]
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
  refine ⟨θ • y, hren.congr fun i hi => ?_⟩
  cases i with
  | env =>
    show θ • gLr = (Env.liberal M sem E F).part x.env
    rw [hat.env]
    exact (lib_part_smul θ _).symm
  | lock ℓ => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
  | ent a => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
  | _ => exact SSA.V4e6bef02.SC.Pool.RoundPool.part_eq hround _ _ rfl

theorem proof_copyKept_of_step {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hne : NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x)
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Zr}
    (hst : Step M sem r.2.1 g s B N σ') : CopyKept θ pre x r.2.1 σ' := by
  refine ⟨fun ℓ hℓ hfree => ?_, fun a ha =>
    absurd (hat.thPriv (Finset.mem_sdiff.1 ha).1) (Finset.mem_sdiff.1 ha).2⟩
  obtain ⟨hℓd, hℓp⟩ := Finset.mem_sdiff.1 hℓ
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hℓd
  have hfe := hfree e he
  set m := bdPerm pre ℓ with hm
  set n := θ⁻¹ m with hn
  have hθn : θ n = m := FinPerm.apply_inv_self θ m

  have hreal : (θ • r.2.1).lk.val m = some (bdPerm pre • e) := by
    have h1 := hat.tbl.lk m
    have h2 : (bdPerm pre • x.pool).lk.val m = some (bdPerm pre • e) :=
      FMap.smul_val_of_some (bdPerm pre) he
    rw [h2] at h1
    dsimp only at h1
    have h3 : (bdPerm pre • e).2.isHeld = false := by
      obtain ⟨R, le⟩ := e
      cases le with
      | free p => rfl
      | held => exact absurd hfe (by simp [LockE.isHeld])
    simp only [h3, or_true, ↓reduceIte] at h1
    exact h1
  rw [← hθn, Cfg.smul_toTbl, Cfg.smul_toTbl, Tbl.smul_lk, Tbl.smul_lk, FMap.smul_val_apply,
    FMap.smul_val_apply]
  rw [← hθn, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at hreal
  rcases proof_step_lk_cases hst n with h | h | ⟨c, p, hp, hnp⟩
  · rw [h]
  · rw [h] at hreal
    exact absurd hreal (by simp)
  · exfalso
    obtain ⟨g₀, hg₀⟩ := hat.proof_ownProd
    refine hne g₀ g₀ l.2.1 hg₀ RawChain.nil ℓ hℓ hfree ?_

    have hpl : l.2.1.pool.val (θ s) = some (Tree.bind (θ • c) fun z => Tree.ret (τz z), θ • p) := by
      rw [hat.round.pool, Cfg.smul_pool, FMap.smul_val_of_some θ hp]
      rfl
    have hmem : Slot.thr (θ s) ∈ l.2.1.slots.filter fun i => slotOwn i :=
      Finset.mem_filter.2 ⟨Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hpl), rfl⟩
    obtain ⟨r₀, -, hj⟩ := hg₀.take hmem
    have hpart : l.2.1.part ((Env.liberal M sem E F).part x.env) (Slot.thr (θ s)) = θ • p := by
      simp only [Cfg.part, hpl, Option.map_some, Option.getD_some]
    rw [hpart] at hj
    apply cell_subset_of_join hj
    have hm' : θ n ∈ p.2.2.1.dom.map θ.toEmbedding := Finset.mem_map_of_mem θ.toEmbedding hnp
    rw [hθn] at hm'
    exact hm'

theorem proof_s4StepCopyOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4StepCopyOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro _ t ot u Ls θ pre gh x r r' l hat hinv hstep _ _
  cases hstep with
  | mk _ hst _ => exact proof_copyKept_of_step hat.toFwdAtW hinv.i4k hst

end

end SSA.V7f394f5c.SC.Pool
