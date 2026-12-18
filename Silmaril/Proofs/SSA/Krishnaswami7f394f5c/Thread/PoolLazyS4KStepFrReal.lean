module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyPush.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KStepFrReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours Colours.step Env.liberal LibSt RStart Rd RoundAt Rounds Rounds.of_tr
  forall₂_dropLast forall₂_exists_left forall₂_exists_right forall₂_of_mem forall₂_pairwise)
open _root_.SSA.V76b54c82.SC.Pool (RdL retStepOk)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_estep_down {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {E₀ : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E₀.Q] {D D₀ : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E₀.Q} {r' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q}
    (h : (sys M sem E₀).step (D, σ, q) r') (hD : D₀ ⊆ D) :
    ∃ w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q,
      (sys M sem E₀).step (D₀, σ, q) w ∧ w.1 ⊆ r'.1 ∧ w.2 = r'.2 := by
  cases h with
  | mk hF hst hd =>
    exact ⟨_, EStep.mk hF hst (hd.mono_right (Finset.union_subset_union_left hD)),
      Finset.union_subset_union_left (Finset.union_subset_union_left hD), rfl⟩

theorem proof_frel_fits {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) : Fits sem v.2.1 v.2.2.2.1 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp hside hfit _ _ =>
    obtain ⟨z, hF⟩ := hfit
    exact ⟨z, hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)⟩

theorem proof_sfr_pool_mem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) (a : 𝔸) :
    a ∈ v.2.1.pool.dom ↔ a ∈ u.2.1.pool.dom ∧ a ∉ v.2.2.1.pool.dom := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ =>
    show a ∈ σ₁.pool.dom ↔ a ∈ σ.pool.dom ∧ a ∉ σ₂.pool.dom
    rw [← hP.pool.dom_eq, hsp.pool.mem_dom]
    constructor
    · intro ha
      exact ⟨Or.inl ha, fun h2 => Finset.disjoint_left.1 hsp.pool.disjoint ha h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2

theorem proof_colours_of_doms {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
    {Q : Type u} {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q}
    {L L' : List (Rd 𝔸 S W Fml Y A Q)} (hC : Colours t u L)
    (h : List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A Q => e.2.2.1.pool.dom = e'.2.2.1.pool.dom)
      L L') : Colours t u L' where
  last e' he' := by
    obtain ⟨e, he, hee⟩ := forall₂_exists_right (forall₂_dropLast h) he'
    rw [← hee]
    exact hC.last e he
  apart := forall₂_pairwise h hC.apart fun a b a' b' _ _ ha hb hab => by
    rw [← ha, ← hb]
    exact hab
  cover s hs := by
    rcases hC.cover s hs with ⟨e, he, hse⟩ | h'
    · obtain ⟨e', he', hee⟩ := forall₂_exists_left h he
      exact Or.inl ⟨e', he', hee ▸ hse⟩
    · exact Or.inr h'

theorem proof_sfr_zip {α β γ : Type*} {R : α → β → Prop} {R' : α → γ → Prop} {P : β → γ → Prop} :
    ∀ {L : List α} {L₁ : List β} {L₂ : List γ}, List.Forall₂ R L L₁ → List.Forall₂ R' L L₂ →
      (∀ a ∈ L, ∀ b c, R a b → R' a c → P b c) → List.Forall₂ P L₁ L₂
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2, hP =>
    .cons (hP _ List.mem_cons_self _ _ h1 h2)
      (proof_sfr_zip t1 t2 fun a ha => hP a (List.mem_cons_of_mem _ ha))

theorem proof_sfr_step_stays {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hnr : ∀ y p, σ.pool.val s ≠ some (Tree.ret y, p))
    (hns : ∀ κ p, σ.pool.val s ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    s ∈ σ'.pool.dom := by
  cases h with
  | stop hs => exact absurd hs (hns _ _)
  | stopRest hs => exact absurd hs (hns _ _)
  | ret hs => exact absurd hs (hnr _ _)
  | _ => simp [Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.dom_insert]

theorem proof_sfr_merge {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml Z}
    (hR : FRelOf sem E₀ (Sound M sem E₀) d u v)
    (hF₁ : FitsAt sem v.2.1 v.2.2.2.1 z) (hs₁ : Step M sem v.2.1 v.2.2.2.1 s B N σ₁')
    (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1))
    (hnr : ∀ y p, v.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ σ' : Cfg 𝔸 S W Fml Y, FitsAt sem u.2.1 (E₀.part u.2.2) z ∧
      Step M sem u.2.1 (E₀.part u.2.2) s B N σ' ∧ Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      (sys M sem (E₀.resume M sem d F₀)).step v (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', v.2.2) ∧
      FRelOf sem E₀ (Sound M sem E₀) d (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', v.2.2) := by
  obtain ⟨Du, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₀⟩ := v
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := hR
  cases hJ with
  | mk hsp hside hfit hsub hids =>
  simp only at hF₁ hs₁ hd hnr hDD hsubD hpids hG ⊢
  obtain ⟨ρ₁', hsρ, hP'⟩ := hs₁.rel hP (fun c c' p hc hc' hcb => by
    obtain ⟨c'', hc'', hcc⟩ := hP.thr hc
    obtain rfl := (Prod.mk.inj (Option.some.inj (hc''.symm.trans hc'))).1
    rw [show c'' = Tree.bind c d from hcc]
    exact head_cont d hcb (fun y e => hnr y p (e ▸ hc)))
  obtain ⟨zu, hFu⟩ := hfit
  have hFρ : FitsAt sem ρ₁ g₁ zu := hsp.fitsAt_left hside hFu
  have ez : zu = z := (hP.fitsAt_iff.1 hFρ).unique hF₁
  rw [ez] at hFu
  have hB₂ : Disjoint B (σ₂.pool.dom ∪ σ₂.out.dom) :=
    hd.mono_right (hids.trans Finset.subset_union_left)
  obtain ⟨σ', hs, hsp'⟩ := hsρ.merge_left hsp hside hFu hB₂
  have hdu : Disjoint B (Du ∪ supp z.1) :=
    hd.mono_right (Finset.union_subset_union_left hDD)
  have hstep : (sys M sem E₀).step (Du, σ, q) (Du ∪ N ∪ supp z.1, σ', q) :=
    EStep.mk hFu hs hdu
  have hD₁ : D₁ ⊆ Du ∪ supp z.1 := hsubD z hFu
  refine ⟨σ', hFu, hs, hdu, EStep.mk (part := (E₀.resume M sem d F₀).part) hF₁ hs₁ hd,
    ⟨ρ₁', hP', JRel.mk hsp' hside (hs.fits ⟨z, hFu⟩) (Finset.Subset.refl _)
      (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
      Finset.union_subset_union_left (Finset.union_subset_union_left hDD), ?_, hG.step hstep,
      ?_⟩⟩
  · intro z₁ _ a ha
    have := @hD₁ a
    simp only [Finset.mem_union] at ha this ⊢
    tauto
  · exact hs₁.ids.trans ((Finset.union_subset_union_left hpids).trans Finset.subset_union_left)

theorem proof_sfr_later (hW : NomSepAlg.W1 𝔸 W) {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F₀ : E₀.Q → Prop}
    {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {st : RStart 𝔸 S W Fml Y A E₀.Q}
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E₀.Q}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (h : RoundAt M sem E₀ c F₀ Mid Sp t st (D, σ, q) e) (hS : Sound M sem E₀ (D, σ, q))
    (hS' : Sound M sem E₀ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q)) (hz : supp (𝔸 := 𝔸) z.1 ⊆ D)
    (hF : FitsAt sem σ (E₀.part q) z) (hst : Step M sem σ (E₀.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hs : s ∉ e.2.1.pool.dom) :
    ∃ e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q),
      RoundAt M sem E₀ c F₀ Mid Sp t st (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q) e' ∧
      e'.2.1.pool = e.2.1.pool ∧
      ∃ (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
        (l : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y) (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)),
        e' = (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', e.2.2.2.2)) ∧
        FitsAt sem e.2.1 e.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
        BStep M sem e.2.2.1 s B N l₀ σ₂' ∧
        BigJoin (σ₂'.part (E₀.part e.2.2.2.2)) σ₂'.slots g₁' ∧
        Move sem e.2.1 e.2.2.2.1 l σ₁' g₁' ∧ Fits sem σ₁' g₁' ∧
        Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1) := by
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := e
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, -, hpids⟩ := h.rel
  cases hJ with
  | mk hsp hside _ _ hids =>
  simp only at hDD hsubD hpids hs ⊢
  obtain rfl : D₁ = D := Finset.Subset.antisymm
    ((hsubD z hF).trans (Finset.union_subset (Finset.Subset.refl _) hz)) hDD
  obtain ⟨⟨c₀, p₀⟩, hsc⟩ := FMap.mem_dom_iff.1 hst.mem_pool
  rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
  · exact absurd (by rw [← hP.pool.dom_eq]; exact FMap.mem_dom_of_eq_some hs₁) hs
  obtain ⟨σ₂', g₁', l, ρ₁', hb, hside', hmv, hsp'⟩ :=
    hst.split_right_of hW hsp hside hF
      (fun k v κ e => not_thrFault_step (e ▸ (hS.thread (hsp.pool.right hs₂)).1))
      (hS.thread (hsp.pool.right hs₂)).2 (hd.mono_right Finset.subset_union_left) hs₂
  obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv.rel hP.flip
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  obtain ⟨z', hF'⟩ := hst.fits ⟨z, hF⟩
  have hfit₁ : Fits sem σ₁' g₁' := ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩
  have hv : (W3r M sem E₀ (Tree.go c)).joined.step (D₁, σ₁, (σ₂, g₁, q))
      (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) :=
    Or.inr (EMove.mk hF₁ (RsThr.thr hl.flip (BsThr.mk hb hside')) hmZ hfit₁ hd)
  have hr : (sys M sem (E₀.resume M sem (Tree.go c) F₀)).Reach (D₁, σ₁, (σ₂, g₁, q))
      (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) :=
    reach_resume_iff.2 (Relation.ReflTransGen.single (Or.inl hv))
  have hpids' : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁ ∪ N ∪ supp z.1 := by
    rw [hmZ.ids.1]
    exact (Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2).trans
      (hpids.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  exact ⟨_, ⟨h.start, h.sup, h.fits, h.reach.trans hr, h.valid.reach hr, ρ₁', hP'.flip,
    JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _)
      (hb.ids.trans ((Finset.union_subset_union_left hids).trans Finset.subset_union_left)),
    Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hS', hpids'⟩, hmZ.ids.1,
    σ₂', g₁', l', l, σ₁', rfl, hF₁, hl.flip, hb, hside', hmZ, hfit₁, hd⟩

theorem proof_sfr_core (hW : NomSepAlg.W1 𝔸 W) {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F₀ : E₀.Q → Prop}
    {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {e₀ : Rd 𝔸 S W Fml Y A E₀.Q} {L : List (Rd 𝔸 S W Fml Y A E₀.Q)}
    (hR : Rounds M sem E₀ c F₀ Mid Sp t o D₀ u (e₀ :: L)) (hC : Colours t u (e₀ :: L))
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    (hF : FitsAt sem e₀.2.2.1 e₀.2.2.2.2.1 z)
    (hst : Step M sem e₀.2.2.1 e₀.2.2.2.2.1 s B N σ₁')
    (hd : Disjoint B (e₀.2.1 ∪ supp (𝔸 := 𝔸) z.1))
    (hnr : ∀ y p, e₀.2.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (L' : List (Rd 𝔸 S W Fml Y A E₀.Q)),
      Step M sem u.2.1 (E₀.part u.2.2) s B N σ' ∧ Disjoint B u.1 ∧
      (sys M sem E₀).step u (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2) ∧
      Rounds M sem E₀ c F₀ Mid Sp t o D₀ (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        ((e₀.1, (e₀.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', e₀.2.2.2)) :: L') ∧
      Colours t (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        ((e₀.1, (e₀.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', e₀.2.2.2)) :: L') ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E₀.Q => e'.1 = e.1 ∧
        e'.2.2.1.pool = e.2.2.1.pool ∧
        ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
          (l : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y) (σ' : Cfg 𝔸 S W Fml (Y ⊕ A)),
          e'.2 = (e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', (σ₂', g₁', e.2.2.2.2.2)) ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BStep M sem e.2.2.2.1 s B N l₀ σ₂' ∧
          BigJoin (σ₂'.part (E₀.part e.2.2.2.2.2)) σ₂'.slots g₁' ∧
          Move sem e.2.2.1 e.2.2.2.2.1 l σ' g₁' ∧ Fits sem σ' g₁' ∧
          Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1)) L L' := by
  have hR₀ := hR.rounds e₀ List.mem_cons_self
  obtain ⟨σ', hFu, hsu, hdu, hv, hrel⟩ := proof_sfr_merge (F₀ := F₀) hR₀.rel hF hst hd hnr
  obtain ⟨D, σ, q⟩ := u
  have hstE : (sys M sem E₀).step (D, σ, q) (D ∪ N ∪ supp z.1, σ', q) := EStep.mk hFu hsu hdu
  have hsm : s ∈ e₀.2.2.1.pool.dom := hst.mem_pool
  have hsL : ∀ e ∈ L, s ∉ e.2.2.1.pool.dom := fun e he hse =>
    Finset.disjoint_left.1 ((List.pairwise_cons.1 hC.apart).1 e he) hsm hse
  have hlast : ∀ e ∈ (e₀ :: L).getLast?, ∀ r p, e.2.2.1.pool.val s ≠ some (Tree.ret r, p) := by
    intro e he r p h
    rcases List.mem_cons.1 (List.mem_of_getLast? he) with rfl | heL
    · exact hnr r p h
    · exact hsL e heL (FMap.mem_dom_of_eq_some h)
  obtain ⟨L₁, hR₁, hC₁, hF₂⟩ := Colours.step hW hR hC hFu hsu hdu hlast
  have hS' := hR.sound.step hstE
  have hz := hR.known.supp_whole hFu
  obtain ⟨L', hL'⟩ := forall₂_of_mem (R := fun (e e' : Rd 𝔸 S W Fml Y A E₀.Q) =>
      RoundAt M sem E₀ c F₀ Mid Sp t e'.1 (D ∪ N ∪ supp z.1, σ', q) e'.2 ∧ e'.1 = e.1 ∧
        e'.2.2.1.pool = e.2.2.1.pool ∧
        ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
          (l : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y) (σ' : Cfg 𝔸 S W Fml (Y ⊕ A)),
          e'.2 = (e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', (σ₂', g₁', e.2.2.2.2.2)) ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BStep M sem e.2.2.2.1 s B N l₀ σ₂' ∧
          BigJoin (σ₂'.part (E₀.part e.2.2.2.2.2)) σ₂'.slots g₁' ∧
          Move sem e.2.2.1 e.2.2.2.2.1 l σ' g₁' ∧ Fits sem σ' g₁' ∧
          Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1)) L
    (fun e he => by
      obtain ⟨e'', h1, h2, h3⟩ := proof_sfr_later hW (hR.rounds e (List.mem_cons_of_mem _ he))
        hR.sound hS' hz hFu hsu hdu (hsL e he)
      exact ⟨(e.1, e''), h1, rfl, h2, B, N, z, h3⟩)
  have hR₀' : RoundAt M sem E₀ c F₀ Mid Sp t e₀.1 (D ∪ N ∪ supp z.1, σ', q)
      (e₀.2.1 ∪ N ∪ supp z.1, σ₁', e₀.2.2.2) :=
    ⟨hR₀.start, hR₀.sup, hR₀.fits, hR₀.reach.trans (Relation.ReflTransGen.single (Or.inl hv)),
      hR₀.valid.tr (Or.inl hv), hrel⟩
  have hR' : Rounds M sem E₀ c F₀ Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q)
      ((e₀.1, (e₀.2.1 ∪ N ∪ supp z.1, σ₁', e₀.2.2.2)) :: L') :=
    Rounds.of_tr hW hR (Or.inl hstE) (fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact hR₀'
      · obtain ⟨_, -, h⟩ := forall₂_exists_right hL' he
        exact h.1)
  cases hF₂ with
  | cons h0 hrest =>
  refine ⟨σ', L', hsu, hdu.mono_right Finset.subset_union_left, hstE, hR',
    proof_colours_of_doms hC₁ (.cons ?_ (proof_sfr_zip hrest hL' ?_)), hL'.imp fun _ _ h => h.2⟩
  · obtain ⟨σ₁'', he₁, -⟩ := h0.2.1 hsm
    have h1 := proof_sfr_pool_mem (hR₁.rounds _ List.mem_cons_self).rel
    have h2 := proof_sfr_pool_mem hrel
    ext a
    rw [h1 a, h2 a, he₁]
  · intro e he b e' hb hc
    obtain ⟨σ₁'', x', l, l₀, hb2, -, hpool, -⟩ := hb.2.2 (hsL e he)
    rw [hc.2.2.1, hb2]
    show σ₁''.pool.dom = _
    rw [hpool]

theorem proof_sfr_putOut_ne {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {y : X} {p : Part 𝔸 W Fml} :
    ((σ.dropThr t).putOut t y p).out ≠ FMap.empty := by
  intro h
  have h' : ((σ.dropThr t).putOut t y p).out.val t = some (y, p) := by simp [Cfg.putOut]
  rw [h] at h'
  simp [FMap.empty] at h'

theorem proof_sfr_tin {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {σ : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml} {σ₁ : Cfg 𝔸 S W Fml Z} {g₁ : Part 𝔸 W Fml}
    {s t : 𝔸} {B N N' : Finset 𝔸}
    (hst : Step M sem σ₁ g₁ s B N v'.2.1) (hsu : Step M sem σ g s B N' u'.2.1)
    (hrel : FRelOf sem E₀ I d u' v') (htB : t ∉ B)
    (hnr : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hns : ∀ κ p, σ₁.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (ht : t ∈ σ.pool.dom) :
    (t ∈ v'.2.1.pool.dom ↔ t ∈ σ₁.pool.dom) ∧ t ∈ u'.2.1.pool.dom := by
  by_cases hts : s = t
  · subst hts
    have h1 : s ∈ v'.2.1.pool.dom := proof_sfr_step_stays hst hnr hns
    obtain ⟨⟨c₀, p₀⟩, hc⟩ := FMap.mem_dom_iff.1 h1
    exact ⟨iff_of_true h1 hst.mem_pool, FMap.mem_dom_of_eq_some (frel_pool_thr hrel hc)⟩
  · have hne : t ≠ s := fun h => hts h.symm
    refine ⟨?_, ?_⟩
    · rw [FMap.mem_dom_iff, FMap.mem_dom_iff, (SSA.SC.Pool.Step.pool_val_of_ne hst) hne htB]
    · rw [FMap.mem_dom_iff, (SSA.SC.Pool.Step.pool_val_of_ne hsu) hne htB]
      exact FMap.mem_dom_iff.1 ht

theorem proof_sfr_tc {α β : Type*} {P : α → Prop} {P' : β → Prop} {R : α → β → Prop} {a : α} {b : β}
    {L : List α} {L' : List β} (hab : P' b ↔ P a) (h : List.Forall₂ R L L')
    (hR : ∀ x y, R x y → (P' y ↔ P x)) {X X' : Prop} (hX : X) (hX' : X') :
    (X' ∧ ∀ e ∈ b :: L', ¬ P' e) ↔ (X ∧ ∀ e ∈ a :: L, ¬ P e) := by
  have h2 : List.Forall₂ (fun x y => P' y ↔ P x) (a :: L) (b :: L') := .cons hab (h.imp hR)
  have he := sf_ex_iff h2 (fun _ _ h => h)
  constructor
  · rintro ⟨-, h'⟩
    refine ⟨hX, fun e he' hp => ?_⟩
    obtain ⟨e', he'', hp'⟩ := he.2 ⟨e, he', hp⟩
    exact h' e' he'' hp'
  · rintro ⟨-, h'⟩
    refine ⟨hX', fun e he' hp => ?_⟩
    obtain ⟨e', he'', hp'⟩ := he.1 ⟨e, he', hp⟩
    exact h' e' he'' hp'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_sfRealOk : SFRealOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u p₀ Lt θ pre gh x r r' l _hat hI hstep _hout
  have hW : NomSepAlg.W1 𝔸 W := H.fwd.back.w1
  have hRs : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u (p₀.1 :: Lt.map Prod.fst) :=
    hI.rounds
  have hCs : Colours t u (p₀.1 :: Lt.map Prod.fst) := hI.colours
  have htin := hI.tin
  obtain ⟨p, hp, v, hv, hv1, hv2⟩ := hI.head
  obtain rfl : p₀ = p := Option.some.inj hp
  have hR₀ := hRs.rounds p₀.1 List.mem_cons_self
  have htB : ∀ B : Finset 𝔸, Disjoint B u.1 → t ∉ B := fun B hB h =>
    Finset.disjoint_left.1 hB h hRs.tid
  obtain ⟨⟨st₀, D₁, σ₁, σ₂, g₁, q₁⟩, O₀⟩ := p₀
  have hns : ∀ κ pp, σ₁.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, pp) :=
    fun κ pp h => Set.notMem_empty _ (hR₀.valid.here.2.stop κ pp h)
  obtain ⟨rD, rσ, rq⟩ := r
  rcases hv with rfl | ⟨hLt, hro, hstv⟩
  ·
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv2
    subst rσ rq
    cases hstep with
    | @mk _ _ σ' _ s B N z hF hst hd =>
    by_cases hret : ∃ y pp, σ₁.pool.val s = some (Tree.ret y, pp)
    ·
      obtain ⟨y, pp, hy⟩ := hret
      obtain rfl : t = s := (hR₀.valid.ret_id hy).symm
      have hLt : Lt = [] := by
        cases Lt with
        | nil => rfl
        | cons p₁ Lt₁ =>
          exact absurd (FMap.mem_dom_of_eq_some hy)
            (hCs.last (st₀, D₁, σ₁, σ₂, g₁, q₁) (by simp))
      obtain ⟨-, rfl⟩ := (SSA.SC.Pool.Step.eq_ret hst) hy
      exact Or.inl ⟨hLt, proof_sfr_putOut_ne, _,
        EStep.mk hF hst (hd.mono_right (Finset.union_subset_union_left hv1)),
        Finset.union_subset_union_left (Finset.union_subset_union_left hv1), rfl⟩
    ·
      push Not at hret
      have hd' : Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z.1) :=
        hd.mono_right (Finset.union_subset_union_left hv1)
      obtain ⟨σu', Lt', hsu, hBu, hstu, hR', hC', hF2⟩ := proof_sfr_core hW hRs hCs hF hst hd' hret
      obtain ⟨hta, htu⟩ := proof_sfr_tin hst hsu (hR'.rounds _ List.mem_cons_self).rel (htB B hBu)
        hret hns htin
      have hF2' := List.forall₂_map_left_iff.1 hF2
      refine Or.inr ⟨s, _, _, Lt', hstu, hR', hC', htu,
        ⟨_, Or.inl rfl, Finset.union_subset_union_left (Finset.union_subset_union_left hv1), rfl⟩,
        proof_sfr_tc (P := fun p : RdL M sem E G F c τ Jr => t ∈ p.1.2.2.1.pool.dom)
          (P' := fun e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) => t ∈ e.2.2.1.pool.dom)
          hta hF2' (fun a b h => by simp only [h.2.1]) htin htu, rfl, hst.mem_pool,
        ⟨B, N, z, hF, hst, hd', rfl, rfl⟩, hF2'⟩
  ·
    have hLt' : Lt = [] := hLt
    subst hLt'
    cases hstv with
    | @mk _ _ σ₀' _ s₀ B₀ N₀ z₀ hF₀ hst₀ hd₀ =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv2
    subst rσ rq
    have hout₁ : σ₁.out = FMap.empty := sf_fmap_empty (frel_out_none hR₀.rel)
    obtain ⟨y, pp, hy⟩ : ∃ y pp, σ₁.pool.val s₀ = some (Tree.ret y, pp) := by
      by_contra hn
      push Not at hn
      exact hro ((hst₀.out_eq hn).trans hout₁)
    obtain rfl : t = s₀ := (hR₀.valid.ret_id hy).symm
    obtain ⟨-, rfl⟩ := (SSA.SC.Pool.Step.eq_ret hst₀) hy
    have hD₁r : D₁ ⊆ rD := (Finset.subset_union_left.trans Finset.subset_union_left).trans hv1
    cases hstep with
    | @mk _ _ σ' _ s B N z hF hst hd =>
    obtain ⟨v', hv'1, hv'2, hv'3, hv'4⟩ := retStepOk M sem (Y ⊕ A) hW
      (Env.goOn M sem E F (Tree.go c)) rD σ₁ (σ₂, g₁, q₁) t y pp _
      ((hR₀.known hW).mono hD₁r) ⟨z₀, hF₀⟩ hy (EStep.mk hF hst hd)
    cases hv'1 with
    | @mk _ _ σ₁' _ s₁ B₁ N₁ z₁ hF₁ hst₁ hd₁ =>
    have hnr₁ : ∀ y' p', σ₁.pool.val s₁ ≠ some (Tree.ret y', p') := by
      intro y' p' h'
      obtain rfl : t = s₁ := (hR₀.valid.ret_id h').symm
      obtain ⟨-, rfl⟩ := (SSA.SC.Pool.Step.eq_ret hst₁) h'
      simp [Cfg.putOut, Cfg.dropThr] at hv'2
    have hd₁' : Disjoint B₁ (D₁ ∪ supp (𝔸 := 𝔸) z₁.1) :=
      hd₁.mono_right (Finset.union_subset_union_left hD₁r)
    obtain ⟨σu', Lt', hsu, hBu, hstu, hR', hC', hF2⟩ := proof_sfr_core hW hRs hCs hF₁ hst₁ hd₁' hnr₁
    obtain ⟨hta, htu⟩ := proof_sfr_tin hst₁ hsu (hR'.rounds _ List.mem_cons_self).rel (htB B₁ hBu)
      hnr₁ hns htin
    have hLt'' : Lt' = [] := List.forall₂_nil_left_iff.1 hF2
    subst hLt''
    obtain ⟨-, h3⟩ := Prod.mk.inj hv'3
    obtain ⟨h4, -⟩ := Prod.mk.inj h3
    obtain ⟨w, hw, hw1, hw2⟩ := proof_estep_down hv'4 (D₀ := D₁ ∪ N₁ ∪ supp (𝔸 := 𝔸) z₁.1)
      (Finset.union_subset_union_left (Finset.union_subset_union_left hD₁r))
    refine Or.inr ⟨s₁, _, _, [], hstu, hR', hC', htu,
      ⟨w, Or.inr ⟨rfl, ?_, hw⟩, hw1, hw2.symm⟩,
      proof_sfr_tc (P := fun p : RdL M sem E G F c τ Jr => t ∈ p.1.2.2.1.pool.dom)
        (P' := fun e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) => t ∈ e.2.2.1.pool.dom)
        (R := fun _ _ => False) hta List.Forall₂.nil (fun _ _ h => h.elim) htin htu, rfl,
      hst₁.mem_pool,
      ⟨B₁, N₁, z₁, hF₁, hst₁, hd₁', rfl, rfl⟩, List.Forall₂.nil⟩
    show σ'.out ≠ FMap.empty
    rw [h4]
    exact proof_sfr_putOut_ne

end

end SSA.V7f394f5c.SC.Pool
