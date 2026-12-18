module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryC.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryC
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
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]

theorem proof_cc_take_lk_none {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) {n : 𝔸} (h : σ.lk.val n = none) :
    σ₁.lk.val n = none := by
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
      | acquire ℓ cl r _ _ ht _ _ =>
        have hn : n ≠ ℓ := by rintro rfl; rw [h] at ht; cases ht
        show (σ.lk.insert ℓ _).val n = none
        rw [FMap.val_insert_of_ne _ hn]; exact h
      | destroy ℓ R r _ ht _ =>
        have hn : n ≠ ℓ := by rintro rfl; rw [h] at ht; cases ht
        show (σ.lk.erase ℓ).val n = none
        rw [FMap.val_erase_of_ne _ hn]; exact h
      | join a Q pq _ _ _ => exact h

theorem proof_cc_take_th_none {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) {n : 𝔸} (h : σ.th.val n = none) :
    σ₁.th.val n = none := by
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
      | acquire ℓ cl r _ _ _ _ _ => exact h
      | destroy ℓ R r _ _ _ => exact h
      | join a Q pq _ ht _ =>
        have hn : n ≠ a := by rintro rfl; rw [h] at ht; cases ht
        show (σ.th.erase a).val n = none
        rw [FMap.val_erase_of_ne _ hn]; exact h

theorem proof_cc_chain_lk_none {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') {n : 𝔸} (hn : σ.lk.val n = none) : σ'.lk.val n = none := by
  induction h with
  | nil => exact hn
  | cons hl hm _ ih => exact ih (proof_cc_take_lk_none hl hm hn)

theorem proof_cc_chain_th_none {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') {n : 𝔸} (hn : σ.th.val n = none) : σ'.th.val n = none := by
  induction h with
  | nil => exact hn
  | cons hl hm _ ih => exact ih (proof_cc_take_th_none hl hm hn)

theorem proof_cc_fit_cell {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g f gf : Part 𝔸 W Fml} (hj : Join g f gf)
    (hfit : Fits sem σ gf) {ℓ : 𝔸} (hc : ℓ ∈ g.2.2.1.dom) : σ.lk.val ℓ ≠ none := by
  obtain ⟨z, hF⟩ := hfit
  obtain ⟨E, -, hgE⟩ := hF.prod.take Cfg.env_mem_slots
  have hgE' : Join gf E z := hgE
  have hz := fst_sub_cell (Sub.of_join_left hgE') (fst_sub_cell (Sub.of_join_left hj) hc)
  intro hn
  obtain ⟨c, hc'⟩ := FMap.mem_dom_iff.1 hz
  rw [hF.agree.cells] at hc'
  have : σ.toTbl.lk.val ℓ = none := hn
  rw [this] at hc'
  cases hc'

theorem proof_cc_fit_hdl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g f gf : Part 𝔸 W Fml} (hj : Join g f gf)
    (hfit : Fits sem σ gf) {a : 𝔸} (hc : a ∈ g.2.1.dom) : σ.th.val a ≠ none := by
  obtain ⟨z, hF⟩ := hfit
  obtain ⟨E, -, hgE⟩ := hF.prod.take Cfg.env_mem_slots
  have hgE' : Join gf E z := hgE
  have hz := fst_sub_hdl (Sub.of_join_left hgE') (fst_sub_hdl (Sub.of_join_left hj) hc)
  intro hn
  obtain ⟨c, hc'⟩ := FMap.mem_dom_iff.1 hz
  rw [hF.agree.hdls] at hc'
  have : σ.toTbl.th.val a = none := hn
  rw [this] at hc'
  cases hc'

theorem proof_cc_noCell_of_none {L : Cfg 𝔸 S W Fml Z} {g₀ f gf : Part 𝔸 W Fml} (hj : Join g₀ f gf)
    (hfit : Fits sem L gf) {ℓ : 𝔸} (hn : L.lk.val ℓ = none) : CCNoCell sem L g₀ ℓ := by
  intro σ' g' hch hc
  obtain ⟨gf', -, -, hj', -, hfit'⟩ := hch.frame hj hfit ∅ ∅
  exact proof_cc_fit_cell hj' hfit' hc (proof_cc_chain_lk_none hch hn)

theorem proof_cc_noHdl_of_none {L : Cfg 𝔸 S W Fml Z} {g₀ f gf : Part 𝔸 W Fml} (hj : Join g₀ f gf)
    (hfit : Fits sem L gf) {a : 𝔸} (hn : L.th.val a = none) : CCNoHdl sem L g₀ a := by
  intro σ' g' hch hc
  obtain ⟨gf', -, -, hj', -, hfit'⟩ := hch.frame hj hfit ∅ ∅
  exact proof_cc_fit_hdl hj' hfit' hc (proof_cc_chain_th_none hch hn)

private theorem cc_cell_smul (θ : FinPerm 𝔸) {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : θ ℓ ∈ (θ • p).2.2.1.dom := by
  have h1 : ℓ ∈ p.2.2.1.dom :=
    fst_sub_cell (Sub.of_join_right h) (by simp [cell])
  exact FMap.mem_smul_dom.2 h1

private theorem cc_hdl_smul (θ : FinPerm 𝔸) {p₀ p : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (h : Join p₀ (hdl W a Q) p) : θ a ∈ (θ • p).2.1.dom := by
  have h1 : a ∈ p.2.1.dom :=
    fst_sub_hdl (Sub.of_join_right h) (by simp [hdl])
  exact FMap.mem_smul_dom.2 h1

private theorem cc_join_cell (π : FinPerm 𝔸) {ℓ : 𝔸} {cl : LCell Fml} {x y : Part 𝔸 W Fml}
    (h : Join x (cell W ℓ cl) y) : Join (π • x) (cell W (π ℓ) (π • cl)) (π • y) := by
  have := NomSepAlg.join_smul π h
  rwa [smul_cell] at this

private theorem cc_join_hdl (π : FinPerm 𝔸) {a : 𝔸} {Q : Fml} {x y : Part 𝔸 W Fml}
    (h : Join x (hdl W a Q) y) : Join (π • x) (hdl W (π a) (π • Q)) (π • y) := by
  have := NomSepAlg.join_smul π h
  rwa [smul_hdl] at this

theorem proof_cc_take {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] [Nominal 𝔸 Z]
    (θ : FinPerm 𝔸) {L : Cfg 𝔸 S W Fml Z} {g₀ : Part 𝔸 W Fml}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) (σl : Cfg 𝔸 S W Fml Z)
    (hpre : RawChain sem L g₀ σl (θ • g))
    (hLk : CCLk sem θ L g₀ σ σl) (hTh : CCTh sem θ L g₀ σ σl) :
    ∃ (σl₁ : Cfg 𝔸 S W Fml Z) (l' : MvLbl 𝔸 W Fml Z), IsTake l' ∧
      Move sem σl (θ • g) l' σl₁ (θ • g₁) ∧ CCLk sem θ L g₀ σ₁ σl₁ ∧ CCTh sem θ L g₀ σ₁ σl₁ ∧
      ∀ (m : 𝔸) (R : Fml) (q : Part 𝔸 W Fml), σ₁.lk.val m = some (R, .free q) →
        σ₁.lk.val m = σ.lk.val m ∧ σl₁.lk.val (θ m) = σl.lk.val (θ m) := by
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
        have ht' : σl.lk.val (θ ℓ) = some ((θ • cl).fml, .free (θ • r)) := by
          rcases hLk ℓ with h | h | h
          · rw [h]; erw [ht]; rfl
          · erw [ht] at h; cases h
          · exact absurd (cc_cell_smul θ hj) (h _ _ hpre)
        refine ⟨σl.withTbl (σl.toTbl.lkIns (θ ℓ) ((θ • cl).fml, .held)),
          .node (.acquire (θ ℓ) (θ • r)), trivial, ?_, ?_, hTh, ?_⟩
        · refine Move.node (EAct.node trivial ?_) (Finset.disjoint_empty_left _)
          exact TAct.acquire (θ ℓ) (θ • cl) (θ • r) hh (cc_join_cell θ hj) ht'
            (cc_join_cell θ hj₁) (NomSepAlg.join_smul θ hj')
        · intro n
          by_cases hn : n = ℓ
          · subst hn
            left
            show (σl.lk.insert (θ n) _).val (θ n) = ((σ.lk.insert n _).val n).map _
            rw [FMap.val_insert_self, FMap.val_insert_self]
            rfl
          · have hθ : θ n ≠ θ ℓ := fun h' => hn (MulAction.injective θ h')
            show (σl.lk.insert (θ ℓ) _).val (θ n) = ((σ.lk.insert ℓ _).val n).map _ ∨
              (σ.lk.insert ℓ _).val n = none ∨ _
            rw [FMap.val_insert_of_ne _ hθ, FMap.val_insert_of_ne _ hn]
            exact hLk n
        · intro m R q hq
          have hmn : m ≠ ℓ := by
            rintro rfl
            have : (σ.lk.insert m (cl.fml, LockE.held)).val m = some (R, .free q) := hq
            rw [FMap.val_insert_self] at this
            cases this
          have hθ : θ m ≠ θ ℓ := fun h' => hmn (MulAction.injective θ h')
          exact ⟨FMap.val_insert_of_ne _ hmn _, FMap.val_insert_of_ne _ hθ _⟩
      | destroy ℓ R r hj ht hj' =>
        have ht' : σl.lk.val (θ ℓ) = some (θ • R, .free (θ • r)) := by
          rcases hLk ℓ with h | h | h
          · rw [h]; erw [ht]; rfl
          · erw [ht] at h; cases h
          · exact absurd (cc_cell_smul θ hj) (h _ _ hpre)
        refine ⟨σl.withTbl (σl.toTbl.lkDel (θ ℓ)), .node (.destroy (θ ℓ) (θ • r)), trivial,
          ?_, ?_, hTh, ?_⟩
        · refine Move.node (EAct.node trivial ?_) (Finset.disjoint_empty_left _)
          have hj₂ := cc_join_cell θ hj
          exact TAct.destroy (θ ℓ) (θ • R) (θ • r) hj₂ ht' (NomSepAlg.join_smul θ hj')
        · intro n
          by_cases hn : n = ℓ
          · subst hn
            left
            show (σl.lk.erase (θ n)).val (θ n) = ((σ.lk.erase n).val n).map _
            rw [FMap.val_erase_self, FMap.val_erase_self]
            rfl
          · have hθ : θ n ≠ θ ℓ := fun h' => hn (MulAction.injective θ h')
            show (σl.lk.erase (θ ℓ)).val (θ n) = ((σ.lk.erase ℓ).val n).map _ ∨
              (σ.lk.erase ℓ).val n = none ∨ _
            rw [FMap.val_erase_of_ne _ hθ, FMap.val_erase_of_ne _ hn]
            exact hLk n
        · intro m R' q hq
          have hmn : m ≠ ℓ := by
            rintro rfl
            have : (σ.lk.erase m).val m = some (R', .free q) := hq
            rw [FMap.val_erase_self] at this
            cases this
          have hθ : θ m ≠ θ ℓ := fun h' => hmn (MulAction.injective θ h')
          exact ⟨FMap.val_erase_of_ne _ hmn, FMap.val_erase_of_ne _ hθ⟩
      | join a Q pq hj ht hj' =>
        have ht' : σl.th.val (θ a) = some (θ • Q, .stopped (θ • pq)) := by
          rcases hTh a with h | h | h
          · rw [h]; erw [ht]; rfl
          · erw [ht] at h; cases h
          · exact absurd (cc_hdl_smul θ hj) (h _ _ hpre)
        refine ⟨σl.withTbl (σl.toTbl.thDel (θ a)), .node (.join (θ a) (θ • pq)), trivial,
          ?_, hLk, ?_, ?_⟩
        · refine Move.node (EAct.node trivial ?_) (Finset.disjoint_empty_left _)
          exact TAct.join (θ a) (θ • Q) (θ • pq) (cc_join_hdl θ hj) ht'
            (NomSepAlg.join_smul θ hj')
        · intro n
          by_cases hn : n = a
          · subst hn
            left
            show (σl.th.erase (θ n)).val (θ n) = ((σ.th.erase n).val n).map _
            rw [FMap.val_erase_self, FMap.val_erase_self]
            rfl
          · have hθ : θ n ≠ θ a := fun h' => hn (MulAction.injective θ h')
            show (σl.th.erase (θ a)).val (θ n) = ((σ.th.erase a).val n).map _ ∨
              (σ.th.erase a).val n = none ∨ _
            rw [FMap.val_erase_of_ne _ hθ, FMap.val_erase_of_ne _ hn]
            exact hTh n
        · intro m R q _
          exact ⟨rfl, rfl⟩

theorem proof_cc_chain (θ : FinPerm 𝔸) {L : Cfg 𝔸 S W Fml Z} {g₀ : Part 𝔸 W Fml}
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} (h : RawChain sem σ g σ' g') :
    ∀ σl : Cfg 𝔸 S W Fml Z, RawChain sem L g₀ σl (θ • g) →
      CCLk sem θ L g₀ σ σl → CCTh sem θ L g₀ σ σl →
      ∃ σl' : Cfg 𝔸 S W Fml Z, RawChain sem σl (θ • g) σl' (θ • g') ∧
        ∀ (m : 𝔸) (R : Fml) (q : Part 𝔸 W Fml), σ'.lk.val m = some (R, .free q) →
          σ.lk.val m = some (R, .free q) ∧ σl'.lk.val (θ m) = σl.lk.val (θ m) := by
  induction h with
  | nil => exact fun σl _ _ _ => ⟨σl, .nil, fun _ _ _ hq => ⟨hq, rfl⟩⟩
  | cons hl hm _ ih =>
    intro σl hpre hLk hTh
    obtain ⟨σl₁, l', hl', hm', hLk₁, hTh₁, hkeep⟩ := proof_cc_take θ hl hm σl hpre hLk hTh
    obtain ⟨σl', hch, hend⟩ := ih σl₁ ((RawChain.snoc hpre) hl' hm') hLk₁ hTh₁
    refine ⟨σl', .cons hl' hm' hch, fun m R q hq => ?_⟩
    obtain ⟨h1, h2⟩ := hend m R q hq
    obtain ⟨h3, h4⟩ := hkeep m R q h1
    exact ⟨h3 ▸ h1, h2.trans h4⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr X' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] [Nominal 𝔸 X'] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}

theorem proof_cc_start_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    {X' : Type u} {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 X']
    {M : Machine 𝔸 S W} {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hN : S4NoExpSubOk (Y := Y) M sem own)
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hne : NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x)
    {σ : Cfg 𝔸 S W Fml X'} (hT : σ.toTbl = r.2.1.toTbl) {g f : Part 𝔸 W Fml}
    (hsub : Sub (θ • g) ((Env.liberal M sem E₀ F).part x.env)) (hj : Join (θ • g) f (shown x)) :
    CCLk sem θ l.2.1 (θ • g) σ l.2.1 := by
  intro n
  have hσ : σ.lk.val n = r.2.1.lk.val n := by
    have := congrArg (fun T : Tbl 𝔸 W Fml => T.lk.val n) hT
    exact this
  rw [hσ]
  have hθr : (θ • r.2.1).lk.val (θ n) = (r.2.1.lk.val n).map (fun e => θ • e) :=
    FMap.smul_val_apply θ _ n
  have h1 := hat.tbl.lk (θ n)
  change (θ • r.2.1).lk.val (θ n) = _ at h1
  rw [hθr] at h1
  cases hc : (bdPerm pre • x.pool).lk.val (θ n) with
  | none =>
    rw [hc] at h1
    dsimp only at h1
    by_cases hp : θ n ∈ x.park.2.2.1.dom
    · right; left
      simp only [hp, or_true, ite_true] at h1
      exact Option.map_eq_none_iff.1 h1
    · left
      simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1
      exact h1.symm
  | some e =>
    rw [hc] at h1
    dsimp only at h1
    by_cases hq : θ n ∈ x.priv ∨ e.2.isHeld = false
    · right; right
      rcases hq with hpv | hfr
      · refine proof_cc_noCell_of_none hj hat.fitL ?_
        cases hl : l.2.1.lk.val (θ n) with
        | none => rfl
        | some v => exact absurd hpv (fwdW_priv_lk hat (FMap.mem_dom_of_eq_some hl))
      · by_cases hpv : θ n ∈ x.priv
        · refine proof_cc_noCell_of_none hj hat.fitL ?_
          cases hl : l.2.1.lk.val (θ n) with
          | none => rfl
          | some v => exact absurd hpv (fwdW_priv_lk hat (FMap.mem_dom_of_eq_some hl))
        · obtain ⟨m₀, hm₀⟩ : ∃ m₀, bdPerm pre m₀ = θ n :=
            ⟨(bdPerm pre)⁻¹ (θ n), FinPerm.apply_inv_self _ _⟩
          rw [← hm₀, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at hc
          obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 hc
          have hfix := kst_own_lk_fix hat he₀
          rw [hfix] at hm₀
          subst hm₀
          intro σ' g' hch
          have := hN hat hne (θ • g) g' σ' hsub hch (θ n)
            (Finset.mem_sdiff.2 ⟨FMap.mem_dom_of_eq_some he₀, hpv⟩)
            (fun e' he' => by
              rw [he₀] at he'
              cases he'
              rw [← mh_isHeld_smul (bdPerm pre)]
              exact hfr)
          rwa [hfix] at this
    · left
      simp only [hq, ite_false] at h1
      exact h1.symm

theorem proof_cc_start_th {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    {X' : Type u} {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 X']
    {M : Machine 𝔸 S W} {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    {σ : Cfg 𝔸 S W Fml X'} (hT : σ.toTbl = r.2.1.toTbl) {g f : Part 𝔸 W Fml}
    (hj : Join (θ • g) f (shown x)) :
    CCTh sem θ l.2.1 (θ • g) σ l.2.1 := by
  intro a
  have hσ : σ.th.val a = r.2.1.th.val a := by
    have := congrArg (fun T : Tbl 𝔸 W Fml => T.th.val a) hT
    exact this
  rw [hσ]
  have hθr : (θ • r.2.1).th.val (θ a) = (r.2.1.th.val a).map (fun e => θ • e) :=
    FMap.smul_val_apply θ _ a
  have h1 := hat.tbl.th (θ a)
  change (θ • r.2.1).th.val (θ a) = _ at h1
  rw [hθr] at h1
  by_cases hd : θ a ∈ (bdPerm pre • x.pool).th.dom
  · right; right
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, bdPerm pre m₀ = θ a :=
      ⟨(bdPerm pre)⁻¹ (θ a), FinPerm.apply_inv_self _ _⟩
    have hd₀ : m₀ ∈ x.pool.th.dom := by
      rw [← hm₀, Cfg.smul_toTbl, Tbl.smul_th] at hd
      exact FMap.mem_smul_dom.1 hd
    have hpv : m₀ ∈ x.priv := hat.thPriv hd₀
    have hfix := mh_priv_fix hat hpv
    rw [hfix] at hm₀
    subst hm₀
    refine proof_cc_noHdl_of_none hj hat.fitL ?_
    cases hl : l.2.1.th.val (θ a) with
    | none => rfl
    | some v => exact absurd hpv (fwdW_priv_th hat (FMap.mem_dom_of_eq_some hl))
  · simp only [hd, ite_false] at h1
    by_cases hp : θ a ∈ x.park.2.1.dom
    · right; left
      simp only [hp, or_true, ite_true] at h1
      exact Option.map_eq_none_iff.1 h1
    · left
      simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1
      exact h1.symm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

theorem proof_s4CarryChainOk {own : W → Finset 𝔸} (hL : S4LibShownOk (Y := Y) M sem own)
    (hN : S4NoExpSubOk (Y := Y) M sem own) : S4CarryChainOk (Y := Y) M sem own := by
  intro Z Zr X' _ _ _ E₀ _ G Rs F τz d θ pre gh x r l hat hne σ σ' g g' hT hg hch
  have hsub : Sub (θ • g) ((Env.liberal M sem E₀ F).part x.env) := by
    obtain ⟨f, hf⟩ := hg
    refine ⟨θ • f, ?_⟩
    rw [← fwdW_lib hat]
    exact NomSepAlg.join_smul θ hf
  obtain ⟨f₀, hf₀⟩ := Sub.trans hsub (hL hat hne)
  have hj : Join (θ • g) f₀ (shown x) := join_comm hf₀
  obtain ⟨σl', hch', hend⟩ := proof_cc_chain θ hch l.2.1 .nil (proof_cc_start_lk hN hat hne hT hsub hj)
    (proof_cc_start_th hat hT hj)
  exact ⟨σl', hch', hend⟩

end

end SSA.V7f394f5c.SC.Pool
