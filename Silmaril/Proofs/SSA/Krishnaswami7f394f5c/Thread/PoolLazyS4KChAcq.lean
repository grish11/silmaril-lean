module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopy.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KChAcq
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
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_s4ca_take_new {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {lb : SSA.Pool.Lbl 𝔸 W Fml} (hl : IsTake (X := X) (.node lb)) : lb.new = ∅ := by
  cases lb <;> first | exact hl.elim | rfl

theorem proof_s4ca_take_plain {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {lb : SSA.Pool.Lbl 𝔸 W Fml} (hl : IsTake (X := X) (.node lb)) : lb.plain := by
  cases lb <;> first | exact hl.elim | trivial

theorem proof_s4ca_move_bare {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (h : Move sem σ g l σ' g') : Move sem (s4caBare σ) g l (s4caBare σ') g' := by
  cases h with
  | quiet _ => exact hl.elim
  | cont _ _ _ => exact hl.elim
  | node hact _ =>
    exact .node hact (by rw [proof_s4ca_take_new hl]; exact Finset.disjoint_empty_left _)

theorem proof_s4ca_chain_bare {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') : RawChain sem (s4caBare σ) g (s4caBare σ') g' := by
  induction h with
  | nil => exact .nil
  | cons hl hm _ ih => exact .cons hl (proof_s4ca_move_bare hl hm) ih

theorem proof_s4ca_cut {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {m : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)}
    (h : RawChain sem σ g σ' g') (hm : m ∈ g'.2.2.1.dom) (he : σ.lk.val m = some e) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml X) (g₂ : Part 𝔸 W Fml), RawChain sem σ g σ₂ g₂ ∧
      m ∈ g₂.2.2.1.dom ∧ σ₂.lk.val m = some e := by
  induction h with
  | nil => exact ⟨_, _, .nil, hm, he⟩
  | @cons σ₀ σ₁ σ₂ g₀ g₁ g₂ l hl hmv _ ih =>
    by_cases h0 : m ∈ g₀.2.2.1.dom
    · exact ⟨_, _, .nil, h0, he⟩
    · have he1 : σ₁.lk.val m = some e := by
        cases hmv with
        | quiet _ => exact hl.elim
        | cont _ _ _ => exact hl.elim
        | node hact _ =>
          rcases tact_lk_cases (hact.tact_of_plain (proof_s4ca_take_plain hl)) m with h' | h' | h'
          · exact h'.trans he
          · exact absurd (h'.symm.trans he) (by simp)
          · exact absurd h' h0
      obtain ⟨σ₃, g₃, hc, hm3, he3⟩ := ih hm he1
      exact ⟨σ₃, g₃, .cons hl hmv hc, hm3, he3⟩

theorem proof_s4ca_acquire {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g f gf : Part 𝔸 W Fml} {m : 𝔸} {R : Fml}
    {q : Part 𝔸 W Fml} (hc : m ∈ g.2.2.1.dom) (he : σ.lk.val m = some (R, .free q))
    (hj : Join g f gf) (hfit : Fits sem (s4caBare σ) gf) :
    ∃ (σ₃ : Cfg 𝔸 S W Fml X) (g₃ : Part 𝔸 W Fml), Move sem σ g (.node (.acquire m q)) σ₃ g₃ := by
  obtain ⟨z, hF⟩ := hfit
  obtain ⟨c, hc'⟩ := FMap.mem_dom_iff.1 hc
  have hg := join_cell_erase hc'
  have he' : (s4caBare σ).lk.val m = some (R, .free q) := he
  have hz : z.2.2.1.val m = some (LCell.full false R) := by
    rw [hF.agree.cells, he']; rfl
  obtain ⟨E, hE, hgE⟩ := hF.prod.take Cfg.env_mem_slots
  have hgE' : Join gf E z := hgE
  have hlm : Slot.lock m ∈ (s4caBare σ).slots.erase .env :=
    Finset.mem_erase.2 ⟨by simp, Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some he')⟩
  obtain ⟨e', -, hq⟩ := hE.take hlm
  rw [Cfg.part_lock_of he'] at hq
  have hq' : Join q e' E := hq
  obtain ⟨fE, hfE, hgz⟩ := join_assoc hj hgE'
  obtain ⟨w, hw, hwc⟩ := join_xchg hg hgz
  obtain ⟨hfml, hheld⟩ := cell_sub_full ⟨w, hwc⟩ hz
  have hcf : c.held = false := by
    cases h : c.held
    · rfl
    · exact absurd (hheld h) (by simp)
  have hwc' := cell_flip hwc hz (Or.inr rfl) true
  obtain ⟨a, ha, haz⟩ := join_xchg hw hwc'
  obtain ⟨bc, -, hqbc⟩ := join_assoc hq' (join_comm hfE)
  obtain ⟨p', hp', -⟩ := join_assoc' haz hqbc
  have hlk : σ.toTbl.lk.val m = some (c.fml, .free q) := by rw [hfml]; exact he
  exact ⟨_, _, .node (.node trivial (.acquire m c q hcf hg hlk ha hp'))
    (Finset.disjoint_empty_left _)⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
omit [DecidableEq 𝔸] in
private theorem s4ca_slotOwn_smul (π : FinPerm 𝔸) (i : Slot 𝔸) : slotOwn (π • i) = slotOwn i := by
  cases i <;> rfl

theorem proof_s4ca_bare_fit {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g₀ : Part 𝔸 W Fml}
    (hBJ : BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀) :
    ∃ f gf : Part 𝔸 W Fml, Join (θ⁻¹ • g₀) f gf ∧ Fits sem (s4caBare r.2.1) gf := by
  set σr := r.2.1 with hσr
  set gLr := (Env.liberal M sem E F).part r.2.2.2.2 with hgLr
  set Gp := r.2.2.2.1 with hGp
  obtain ⟨z, hz⟩ := hat.fitR
  have hprod : BigJoin (σr.part Gp) σr.slots z := hz.prod
  obtain ⟨k, -, hk⟩ := hat.prodR.take Cfg.env_mem_slots
  have hk' : Join gLr k Gp := hk
  set own' := σr.slots.filter fun i => slotOwn i with hown'
  set non := σr.slots.filter fun i => ¬ slotOwn i with hnon
  have hsplit : σr.slots = own' ∪ non :=
    (Finset.filter_union_filter_not_eq _ σr.slots).symm
  rw [hsplit] at hprod
  obtain ⟨y1, y2, hy1, hy2, hy12⟩ :=
    BigJoin.split (Finset.disjoint_filter_filter_not _ _ _) hprod
  have henv : Slot.env ∈ own' := Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩
  obtain ⟨y1', hy1', hj⟩ := hy1.take henv
  have hj' : Join Gp y1' y1 := hj
  obtain ⟨y, hy, hky⟩ := join_assoc (join_comm hk') hj'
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
    exact Finset.filter_congr fun i _ => by rw [s4ca_slotOwn_smul]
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
  have hθy : BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) (θ • y) := by
    refine hren.congr fun i hi => ?_
    cases i with
    | env =>
      show θ • gLr = (Env.liberal M sem E F).part x.env
      rw [hat.env]
      exact (lib_part_smul θ _).symm
    | lock ℓ => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
    | ent a => exact absurd (Finset.mem_filter.1 hi).2 (by delta slotOwn; simp)
    | _ => exact SSA.V4e6bef02.SC.Pool.RoundPool.part_eq hround _ _ rfl
  obtain rfl := hBJ.func hθy
  rw [inv_smul_smul]
  refine ⟨k, y1, join_comm hky, z, ?_, hz.agree, hz.good, by simp [s4caBare]⟩

  have hbs : (s4caBare σr).slots = insert .rest (insert .env non) := by
    ext i
    rw [hnon]
    delta slotOwn
    cases i <;> simp [s4caBare, Cfg.slots]
  rw [hbs]
  have hy2' : BigJoin ((s4caBare σr).part y1) non y2 := by
    refine hy2.congr fun i hi => ?_
    have hno := (Finset.mem_filter.1 hi).2
    cases i with
    | lock ℓ => rfl
    | ent a => rfl
    | _ => exact absurd rfl hno
  refine BigJoin.insert (by rw [hnon]; delta slotOwn; simp)
    (BigJoin.insert (by rw [hnon]; delta slotOwn; simp) hy2' hy12) ?_
  exact join_comm (join_emp z)

theorem proof_s4ca_real_entry {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} (hl : x.pool.lk.val ℓ = some (R, .free p)) :
    ∃ e' : Fml × LockE (Part 𝔸 W Fml), r.2.1.lk.val (θ⁻¹ (bdPerm pre ℓ)) = some e' ∧
      e' = (θ⁻¹ • bdPerm pre • R, .free (θ⁻¹ • bdPerm pre • p)) := by
  set m := bdPerm pre ℓ with hm
  have hθn : θ (θ⁻¹ m) = m := FinPerm.apply_inv_self θ m
  have h1 := hat.tbl.lk m
  have h2 : (bdPerm pre • x.pool).lk.val m = some (bdPerm pre • (R, LockE.free p)) :=
    FMap.smul_val_of_some (bdPerm pre) hl
  have h3 : (bdPerm pre • (R, LockE.free p)).2.isHeld = false := rfl
  rw [h2] at h1
  simp only [h3, or_true, ite_true] at h1
  have h4 : (θ • r.2.1).lk.val m = some (bdPerm pre • (R, LockE.free p)) := h1
  rw [← hθn, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at h4
  obtain ⟨e', he', hee⟩ := Option.map_eq_some_iff.1 h4
  refine ⟨e', he', ?_⟩
  rw [← inv_smul_smul θ e', hee]
  rfl

theorem proof_s4ChAcqOk {own : W → Finset 𝔸} : S4ChAcqOk (Y := Y) M sem own := by
  intro Z Zr _ _ E₀ _ G Rs F τz d θ pre gh x r l hat g₀ hBJ ℓ R p hl _ hR

  obtain ⟨e', he', hee⟩ := proof_s4ca_real_entry hat hl
  obtain ⟨f, gf, hj, hfit⟩ := proof_s4ca_bare_fit hat hBJ
  obtain ⟨σ', g', hch, hcell⟩ := hR
  obtain ⟨σ₂, g₂, hch2, hcell2, he2⟩ := proof_s4ca_cut hch hcell he'
  obtain ⟨gf₂, -, -, hj₂, -, hfit₂⟩ := (proof_s4ca_chain_bare hch2).frame hj hfit ∅ ∅
  rw [hee] at he2
  obtain ⟨σ₃, g₃, hmv⟩ := proof_s4ca_acquire hcell2 he2 hj₂ hfit₂
  exact ⟨σ₂, σ₃, g₂, g₃, hch2, hmv⟩

end

end SSA.V7f394f5c.SC.Pool
