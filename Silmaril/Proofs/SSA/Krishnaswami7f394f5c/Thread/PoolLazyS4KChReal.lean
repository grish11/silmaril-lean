module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHypA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KChReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (mh_isHeld_smul)
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']

theorem ChRel.proof_lkIns_held {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {π : FinPerm 𝔸} {T T₂ : Tbl 𝔸 W Fml} (h : ChRel π T T₂) (ℓ : 𝔸)
    (R R' : Fml) : ChRel π (T.lkIns ℓ (R, .held)) (T₂.lkIns (π ℓ) (R', .held)) := by
  refine ⟨fun n e he hf => ?_, h.2⟩
  by_cases hn : n = ℓ
  · subst hn
    have : e = (R, .held) := by
      have := he
      simp only [Tbl.lkIns, FMap.val_insert_self] at this
      exact (Option.some.inj this).symm
    subst this
    simp [LockE.isHeld] at hf
  · have he' : T.lk.val n = some e := by
      simpa only [Tbl.lkIns, FMap.val_insert_of_ne _ hn] using he
    have hπ : π n ≠ π ℓ := fun h' => hn (MulAction.injective π h')
    show (T₂.lk.insert (π ℓ) _).val (π n) = _
    rw [FMap.val_insert_of_ne _ hπ]
    exact h.1 n e he' hf

theorem ChRel.proof_lkDel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {π : FinPerm 𝔸} {T T₂ : Tbl 𝔸 W Fml} (h : ChRel π T T₂) (ℓ : 𝔸) :
    ChRel π (T.lkDel ℓ) (T₂.lkDel (π ℓ)) := by
  refine ⟨fun n e he hf => ?_, h.2⟩
  by_cases hn : n = ℓ
  · subst hn
    simp [Tbl.lkDel] at he
  · have he' : T.lk.val n = some e := by
      simpa only [Tbl.lkDel, FMap.val_erase_of_ne _ hn] using he
    have hπ : π n ≠ π ℓ := fun h' => hn (MulAction.injective π h')
    show (T₂.lk.erase (π ℓ)).val (π n) = _
    rw [FMap.val_erase_of_ne _ hπ]
    exact h.1 n e he' hf

theorem ChRel.proof_thDel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {π : FinPerm 𝔸} {T T₂ : Tbl 𝔸 W Fml} (h : ChRel π T T₂) (a : 𝔸) :
    ChRel π (T.thDel a) (T₂.thDel (π a)) := by
  refine ⟨h.1, fun b Q p hb => ?_⟩
  by_cases hn : b = a
  · subst hn
    simp [Tbl.thDel] at hb
  · have hb' : T.th.val b = some (Q, .stopped p) := by
      simpa only [Tbl.thDel, FMap.val_erase_of_ne _ hn] using hb
    have hπ : π b ≠ π a := fun h' => hn (MulAction.injective π h')
    show (T₂.th.erase (π a)).val (π b) = _
    rw [FMap.val_erase_of_ne _ hπ]
    exact h.2 b Q p hb'

private theorem chr_join_cell (π : FinPerm 𝔸) {ℓ : 𝔸} {cl : LCell Fml} {x y : Part 𝔸 W Fml}
    (h : Join x (cell W ℓ cl) y) : Join (π • x) (cell W (π ℓ) (π • cl)) (π • y) := by
  have := NomSepAlg.join_smul π h
  rwa [smul_cell] at this

private theorem chr_join_hdl (π : FinPerm 𝔸) {a : 𝔸} {Q : Fml} {x y : Part 𝔸 W Fml}
    (h : Join x (hdl W a Q) y) : Join (π • x) (hdl W (π a) (π • Q)) (π • y) := by
  have := NomSepAlg.join_smul π h
  rwa [smul_hdl] at this

theorem proof_chRel_take {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {X' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] [Nominal 𝔸 X']
    (π : FinPerm 𝔸) {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) (σ₂ : Cfg 𝔸 S W Fml X')
    (hR : ChRel π σ.toTbl σ₂.toTbl) :
    ∃ (σ₃ : Cfg 𝔸 S W Fml X') (l' : MvLbl 𝔸 W Fml X'), IsTake l' ∧
      Move sem σ₂ (π • g) l' σ₃ (π • g₁) ∧ ChRel π σ₁.toTbl σ₃.toTbl := by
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
      | acquire ℓ cl r hh hj ht hj₁ hj' =>
        have ht' : σ₂.toTbl.lk.val (π ℓ) = some ((π • cl).fml, .free (π • r)) :=
          hR.1 ℓ _ ht rfl
        refine ⟨σ₂.withTbl (σ₂.toTbl.lkIns (π ℓ) ((π • cl).fml, .held)),
          .node (.acquire (π ℓ) (π • r)), trivial, ?_, ChRel.proof_lkIns_held hR ℓ _ _⟩
        refine Move.node (EAct.node trivial ?_) (Finset.disjoint_empty_left _)
        exact TAct.acquire (π ℓ) (π • cl) (π • r) hh (chr_join_cell π hj) ht'
          (chr_join_cell π hj₁) (NomSepAlg.join_smul π hj')
      | destroy ℓ R r hj ht hj' =>
        have ht' : σ₂.toTbl.lk.val (π ℓ) = some (π • R, .free (π • r)) :=
          hR.1 ℓ _ ht rfl
        refine ⟨σ₂.withTbl (σ₂.toTbl.lkDel (π ℓ)), .node (.destroy (π ℓ) (π • r)), trivial, ?_,
          ChRel.proof_lkDel hR ℓ⟩
        refine Move.node (EAct.node trivial ?_) (Finset.disjoint_empty_left _)
        have hj₂ := chr_join_cell π hj
        exact TAct.destroy (π ℓ) (π • R) (π • r) hj₂ ht' (NomSepAlg.join_smul π hj')
      | join a Q pq hj ht hj' =>
        have ht' : σ₂.toTbl.th.val (π a) = some (π • Q, .stopped (π • pq)) := hR.2 a Q pq ht
        refine ⟨σ₂.withTbl (σ₂.toTbl.thDel (π a)), .node (.join (π a) (π • pq)), trivial, ?_,
          ChRel.proof_thDel hR a⟩
        refine Move.node (EAct.node trivial ?_) (Finset.disjoint_empty_left _)
        exact TAct.join (π a) (π • Q) (π • pq) (chr_join_hdl π hj) ht'
          (NomSepAlg.join_smul π hj')

theorem proof_chRel_chain (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') :
    ∀ (σ₂ : Cfg 𝔸 S W Fml X'), ChRel π σ.toTbl σ₂.toTbl →
      ∃ σ₂' : Cfg 𝔸 S W Fml X', RawChain sem σ₂ (π • g) σ₂' (π • g') := by
  induction h with
  | nil => exact fun σ₂ _ => ⟨σ₂, .nil⟩
  | cons hl hm _ ih =>
    intro σ₂ hR
    obtain ⟨σ₃, l', hl', hm', hR'⟩ := proof_chRel_take π hl hm σ₂ hR
    obtain ⟨σ₄, hch⟩ := ih σ₃ hR'
    exact ⟨σ₄, .cons hl' hm' hch⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}

theorem proof_chr_val_of_smul {𝔸 : Type u} [DecidableEq 𝔸]
    {β : Type u} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    {n : 𝔸} {b : β} (h : (π • m).val n = some b) : m.val (π⁻¹ n) = some (π⁻¹ • b) := by
  rw [FMap.smul_val] at h
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 h
  rw [hb', inv_smul_smul]

theorem proof_chr_key_fix (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hI : BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env))
    {k : 𝔸} (hk : k ∈ x.pool.lk.dom ∪ x.pool.th.dom) : bdPerm pre k = k := by
  have hT := Tbl.supports_iff.1 (Cfg.supports_tbl hI.seenPool)
  have hs : k ∈ x.seen := by
    rcases Finset.mem_union.1 hk with h | h
    · exact FMap.dom_subset_of_supports hT.1 h
    · exact FMap.dom_subset_of_supports hT.2 h
  exact hat.proph.fix hs (Finset.disjoint_left.1 hI.ownWait hk)

theorem proof_fwdW_chRel (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hI : BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env)) :
    ChRel θ⁻¹ l.2.1.toTbl r.2.1.toTbl := by
  refine ⟨fun n e he hf => ?_, fun a Q p ha => ?_⟩
  · have hnd : n ∈ l.2.1.lk.dom := FMap.mem_dom_of_eq_some he
    have hnp : n ∉ x.priv := fun h =>
      Finset.disjoint_left.1 hI.privApart h (Finset.mem_union_left _ hnd)
    have h1 := hat.tbl.lk n
    have key : (θ • r.2.1).lk.val n = some e := by
      have h1' : (θ • r.2.1).lk.val n = _ := h1
      rw [h1']
      cases hb : (bdPerm pre • x.pool).lk.val n with
      | none =>
        simp only
        by_cases hp : n ∈ x.park.2.2.1.dom
        · obtain ⟨-, R, hR⟩ := hI.deadLk n hp
          rw [hR] at he
          cases he
          simp [LockE.isHeld] at hf
        · simp [hp]
          exact he
      | some e₁ =>
        simp only
        by_cases hf₁ : e₁.2.isHeld = false
        · exfalso
          have h0 := proof_chr_val_of_smul hb
          have hk : (bdPerm pre)⁻¹ n ∈ x.pool.lk.dom := FMap.mem_dom_of_eq_some h0
          have hfix := proof_chr_key_fix hat hI (Finset.mem_union_left _ hk)
          rw [FinPerm.apply_inv_self] at hfix
          rw [← hfix] at h0
          have hf₀ : ((bdPerm pre)⁻¹ • e₁).2.isHeld = false := by
            rw [mh_isHeld_smul]; exact hf₁
          generalize (bdPerm pre)⁻¹ • e₁ = e₀ at h0 hf₀
          obtain ⟨R₀, le₀⟩ := e₀
          cases le₀ with
          | held => simp [LockE.isHeld] at hf₀
          | free q =>
            have hc := hI.cpLk _ R₀ q h0 hnp
            rw [hc] at he
            cases he
            simp [LockE.isHeld] at hf
        · simp [hnp, hf₁]
          exact he
    have h2 : r.2.1.lk.val (θ⁻¹ n) = some (θ⁻¹ • e) := proof_chr_val_of_smul key
    exact h2
  · have hnd : a ∈ l.2.1.th.dom := FMap.mem_dom_of_eq_some ha
    have hnp : a ∉ x.priv := fun h =>
      Finset.disjoint_left.1 hI.privApart h (Finset.mem_union_right _ hnd)
    have h1 := hat.tbl.th a
    have key : (θ • r.2.1).th.val a = some (Q, .stopped p) := by
      have h1' : (θ • r.2.1).th.val a = _ := h1
      rw [h1']
      by_cases hd : a ∈ (bdPerm pre • x.pool).th.dom
      · exfalso
        have hd' : (bdPerm pre)⁻¹ a ∈ x.pool.th.dom := by
          have := FMap.mem_smul_dom (π := bdPerm pre) (m := x.pool.th) (a := (bdPerm pre)⁻¹ a)
          rw [FinPerm.apply_inv_self] at this
          exact this.1 hd
        have hfix := proof_chr_key_fix hat hI (Finset.mem_union_right _ hd')
        rw [FinPerm.apply_inv_self] at hfix
        rw [← hfix] at hd'
        obtain ⟨-, -, Q', p', -, hc⟩ := hI.cpTh _ hd' hnp
        rcases hc with hc | hc <;> rw [hc] at ha <;> cases ha
      · rw [ite_eq_right_iff.2 (fun h => absurd h hd)]
        by_cases hp : a ∈ x.park.2.1.dom
        · obtain ⟨-, Q', hQ⟩ := hI.deadTh a hp
          rw [hQ] at ha
          cases ha
        · simp [hp]
          exact ha
    exact proof_chr_val_of_smul key

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

theorem proof_s4ChRealOk {own : W → Finset 𝔸} : S4ChRealOk (Y := Y) M sem own := by
  intro Z Zr _ _ E₀ _ G Rs F τz d θ pre gh x r l hat g₀ g' σ' _hBJ hch ℓ hℓ hnh hcell
  obtain ⟨hdom, hnp⟩ := Finset.mem_sdiff.1 hℓ
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 ((x.pool.lk.hdom ℓ).1 hdom)
  have hI := fwdW_backInv_of_lk hat he
  obtain ⟨R, le⟩ := e
  cases le with
  | held => exact absurd (hnh _ he) (by simp [LockE.isHeld])
  | free p =>
    obtain ⟨σ₂, hch₂⟩ := proof_chRel_chain θ⁻¹ hch r.2.1 (proof_fwdW_chRel hat hI)
    exact ⟨ℓ, R, p, he, hnp, σ₂, θ⁻¹ • g', hch₂, FMap.mem_smul_dom.2 hcell⟩

end

end SSA.V7f394f5c.SC.Pool
