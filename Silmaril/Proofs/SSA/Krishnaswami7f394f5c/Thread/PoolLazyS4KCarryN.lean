module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryN
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (Move.take_frame RawChain slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_s4ns_lift_step {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ f g₀ f' gf : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) (hj : Join g f g₀)
    (hj' : Join g₀ f' gf) (hfit : Fits sem (s4caBare σ) gf) :
    ∃ g₀₁ gf₁ : Part 𝔸 W Fml, Join g₁ f g₀₁ ∧ Join g₀₁ f' gf₁ ∧
      Move sem σ g₀ l σ₁ g₀₁ ∧ Fits sem (s4caBare σ₁) gf₁ := by
  obtain ⟨ff, hff, hgff⟩ := join_assoc hj hj'
  obtain ⟨gf₁, hj₁, -, hfit₁⟩ :=
    Move.take_frame (Or.inl hl) (s4ca_move_bare hl hm) hgff hfit
  obtain ⟨g₀₁, hg₀₁, hg₀₁'⟩ := join_assoc' hj₁ hff
  refine ⟨g₀₁, gf₁, hg₀₁, hg₀₁', ?_, hfit₁⟩
  cases hm with
  | quiet _ => exact hl.elim
  | cont _ _ _ => exact hl.elim
  | node hact hnew =>
    rename_i lb T'
    have hpl : lb.plain := s4ca_take_plain hl
    exact .node (.node hpl ((hact.tact_of_plain hpl).frame hj hg₀₁)) hnew

theorem proof_s4ns_lift {σ σ' : Cfg 𝔸 S W Fml X} {g g' f g₀ f' gf : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') (hj : Join g f g₀) (hj' : Join g₀ f' gf)
    (hfit : Fits sem (s4caBare σ) gf) :
    ∃ g₀' : Part 𝔸 W Fml, Join g' f g₀' ∧ RawChain sem σ g₀ σ' g₀' := by
  induction h generalizing g₀ gf with
  | nil => exact ⟨g₀, hj, .nil⟩
  | cons hl hm _ ih =>
    obtain ⟨g₀₁, gf₁, hj₁, hj₁', hm', hfit₁⟩ := proof_s4ns_lift_step hl hm hj hj' hfit
    obtain ⟨g₀', hj₂, hc⟩ := ih hj₁ hj₁' hfit₁
    exact ⟨g₀', hj₂, .cons hl hm' hc⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_s4ns_bare_fit {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hL : Sub ((Env.liberal M sem E F).part x.env) (shown x)) {g₀ : Part 𝔸 W Fml}
    (hBJ : BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀) :
    ∃ f gf : Part 𝔸 W Fml, Join g₀ f gf ∧ Fits sem (s4caBare l.2.1) gf := by
  set σ := l.2.1 with hσ
  set gL := (Env.liberal M sem E F).part x.env with hgL
  obtain ⟨z, hz⟩ := hat.fitL
  have hprod : BigJoin (σ.part (shown x)) σ.slots z := hz.prod
  set own' := σ.slots.filter fun i => slotOwn i with hown'
  set non := σ.slots.filter fun i => ¬ slotOwn i with hnon
  have hsplit : σ.slots = own' ∪ non :=
    (Finset.filter_union_filter_not_eq _ σ.slots).symm
  rw [hsplit] at hprod
  obtain ⟨y1, y2, hy1, hy2, hy12⟩ :=
    BigJoin.split (Finset.disjoint_filter_filter_not _ _ _) hprod
  have henv : Slot.env ∈ own' := Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩
  obtain ⟨y1', hy1', hj⟩ := hy1.take henv
  have hj' : Join (shown x) y1' y1 := hj
  obtain ⟨g1', hg1', hjg⟩ := hBJ.take henv
  have hjg' : Join gL g1' g₀ := hjg
  have hsame : g1' = y1' := by
    refine hg1'.func (hy1'.congr fun i hi => ?_)
    have hne : i ≠ Slot.env := Finset.ne_of_mem_erase hi
    cases i with
    | env => exact absurd rfl hne
    | _ => rfl
  subst hsame
  obtain ⟨rL, hrL⟩ := hL
  obtain ⟨ac, hac, hacr⟩ := join_xchg (join_comm hrL) hj'
  obtain rfl := join_func hac hjg'
  refine ⟨rL, y1, hacr, z, ?_, hz.agree, hz.good, by simp [s4caBare]⟩
  have hbs : (s4caBare σ).slots = insert .rest (insert .env non) := by
    ext i
    rw [hnon]
    delta slotOwn
    cases i <;> simp [s4caBare, Cfg.slots]
  rw [hbs]
  have hy2' : BigJoin ((s4caBare σ).part y1) non y2 := by
    refine hy2.congr fun i hi => ?_
    have hno := (Finset.mem_filter.1 hi).2
    cases i with
    | lock ℓ => rfl
    | ent a => rfl
    | _ => exact absurd rfl hno
  refine BigJoin.insert (by rw [hnon]; delta slotOwn; simp)
    (BigJoin.insert (by rw [hnon]; delta slotOwn; simp) hy2' hy12) ?_
  exact join_comm (join_emp z)

theorem proof_s4NoExpSubOk {own : W → Finset 𝔸} (hL : S4LibShownOk (Y := Y) M sem own) :
    S4NoExpSubOk (Y := Y) M sem own := by
  intro Z Zr _ _ E₀ _ G Rs F τz d θ pre gh x r l hat hNE g g' σ' hg hch ℓ hℓ hfree
  obtain ⟨g₀, hBJ⟩ := hat.ownProd
  have henv : Slot.env ∈ l.2.1.slots.filter fun i => slotOwn i :=
    Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩
  obtain ⟨g1, -, hjg⟩ := hBJ.take henv
  have hjg' : Join ((Env.liberal M sem E₀ F).part x.env) g1 g₀ := hjg
  obtain ⟨fg, hfg⟩ := hg
  obtain ⟨f, -, hjf⟩ := join_assoc (join_comm hfg) hjg'
  obtain ⟨f', gf, hj', hfit⟩ := proof_s4ns_bare_fit hat (hL hat hNE) hBJ
  obtain ⟨g₀', hj₀', hch₀⟩ := proof_s4ns_lift hch hjf hj' hfit
  intro hc
  refine hNE g₀ g₀' σ' hBJ hch₀ ℓ hℓ hfree ?_
  rw [FMap.join_dom (part_join_iff.1 hj₀').2.2.1]
  exact Finset.mem_union_left _ hc

end

end SSA.V7f394f5c.SC.Pool
