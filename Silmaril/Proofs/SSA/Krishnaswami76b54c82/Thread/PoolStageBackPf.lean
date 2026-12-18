module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorbPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBack.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLinkPf.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBackPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start LzSt.supports_iff)
open _root_.SSA.V6807f849.SC.Pool (Step.doms)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.Named.lazy Env.lazy Env.lazyOf Env.rest LzSt.shown_start LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_bk_lzThr_mono {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u) {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} (h : LzThr M sem E₁ G Rs x B N l x') :
    LzThr M sem E₁ G Rs' x B N l x' := by
  cases h with
  | out h1 h2 h3 h4 h5 h6 => exact .out h1 h2 h3 h4 h5 h6
  | own h1 h2 h3 h4 h5 h6 h7 h8 => exact .own h1 h2 h3 h4 h5 h6 h7 h8
  | resume h1 h2 h3 h4 h5 => exact .resume h1 h2 (hR _ _ _ h3) h4 h5

theorem proof_bk_rest_move_mono {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {hid : E₁.Q → Finset 𝔸} {F : E₁.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u) {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} {acc : Bool}
    (h : (Env.rest M sem E₁ G hid Rs F).move x B N l acc x') :
    (Env.rest M sem E₁ G hid Rs' F).move x B N l acc x' := by
  obtain ⟨hm, h2⟩ := h
  refine ⟨?_, h2⟩
  rcases hm with ⟨h1, h1'⟩ | hm | hm
  · exact Or.inl ⟨proof_bk_lzThr_mono hR h1, h1'⟩
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr hm)

theorem proof_bk_lazy_move_mono {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {hid : E₁.Q → Finset 𝔸} {F : E₁.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u) {y y' : (Env.lazy M sem E₁ G hid Rs F).Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} {acc : Bool}
    (h : (Env.lazy M sem E₁ G hid Rs F).move y B N l acc y') :
    (Env.lazy M sem E₁ G hid Rs' F).move y B N l acc y' := by
  rcases y with x | x <;> rcases y' with x' | x'
  · exact proof_bk_rest_move_mono (hid := hid) (F := F) hR h
  · obtain ⟨y₀, hb, hm, hok⟩ := h
    exact ⟨y₀, hb, proof_bk_rest_move_mono (hid := hid) (F := F) hR hm, hok⟩
  · exact h
  · exact h.elim

theorem proof_bk_lazyOf_part {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (y : (Env.lazyOf M sem E G Rs F).Q) :
    (Env.lazyOf M sem E G Rs F).part y =
      (Env.lazyOf M sem E G Rs' F).part y := by
  rcases y with x | x
  · rfl
  · rfl

theorem proof_bk_lazyOf_reach_mono {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    (sys M sem (Env.lazyOf M sem E G Rs' F)).Reach u v := by
  have hS : Sys.Sim (sys M sem (Env.lazyOf M sem E G Rs F))
      (sys M sem (Env.lazyOf M sem E G Rs' F)) Eq :=
    Sys.Sim.of_le
      (fun _ _ h => by
        cases h with
        | @mk D σ σ' q t B N z hF hst hd =>
          have e := proof_bk_lazyOf_part (M := M) (sem := sem) (E := E) (G := G) (F := F) (Rs := Rs) (Rs' := Rs') q
          exact EStep.mk (e ▸ hF) (e ▸ hst) hd)
      (fun _ b _ h => by
        refine ⟨b, ?_, id⟩
        cases h with
        | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
          have e := proof_bk_lazyOf_part (M := M) (sem := sem) (E := E) (G := G) (F := F) (Rs := Rs) (Rs' := Rs') q
          have e' := proof_bk_lazyOf_part (M := M) (sem := sem) (E := E) (G := G) (F := F) (Rs := Rs) (Rs' := Rs')
            q'
          refine EMove.mk (e ▸ hF) (proof_bk_lazy_move_mono hR hm) ?_ (e' ▸ hfit) hd
          rw [← e, ← e']
          exact hmv)
      (fun _ h => h)
  obtain ⟨_, hr, rfl⟩ := hS.reach rfl h
  exact hr

theorem proof_bk_reach_names {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {X : Type u} [Nominal 𝔸 X] {E' : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E'.Q]
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E'.Q} (h : (sys M sem E').Reach u v) : u.1 ⊆ v.1 := by
  induction h with
  | refl => exact subset_rfl
  | tail _ ht ih =>
    refine ih.trans ?_
    rcases ht with hs | ⟨b, hm⟩
    · cases hs with
      | mk _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
    · cases hm with
      | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_bk_reach_gone {X : Type u} [Nominal 𝔸 X] {E' : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E'.Q]
    {t : 𝔸} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E'.Q} (h : (sys M sem E').Reach u v)
    (ht : t ∈ u.1) (hp : t ∉ u.2.1.pool.dom ∪ u.2.1.out.dom) :
    t ∈ v.1 ∧ t ∉ v.2.1.pool.dom ∪ v.2.1.out.dom := by
  induction h with
  | refl => exact ⟨ht, hp⟩
  | tail _ hs ih =>
    obtain ⟨ht₁, hp₁⟩ := ih
    rcases hs with hs | ⟨b, hm⟩
    · cases hs with
      | mk _ hst hd =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ht₁), fun hin => ?_⟩
        rcases Finset.mem_union.1 ((Step.doms hst).1 hin) with h1 | h1
        · exact hp₁ h1
        · exact Finset.disjoint_left.1 hd h1 (Finset.mem_union_left _ ht₁)
    · cases hm with
      | mk _ _ hmv _ _ =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ht₁), fun hin => ?_⟩
        obtain ⟨hpool, hout⟩ := Move.ids hmv
        rw [hpool] at hin
        rcases Finset.mem_union.1 hin with h1 | h1
        · exact hp₁ (Finset.mem_union_left _ h1)
        · exact hp₁ (Finset.mem_union_right _ (hout h1))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bkp_part_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g g' : Part 𝔸 W Fml}
    {o : Option Fml} (i : Slot 𝔸) (hi : i ≠ .env) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).part g i =
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g' i := by
  cases i with
  | thr a =>
    by_cases ha : a = t
    · subst ha
      simp [Cfg.part, Cfg.one]
    · simp [Cfg.part, Cfg.one, FMap.val_single_of_ne ha]
  | env => exact absurd rfl hi
  | _ => rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bkp_fits_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g : Part 𝔸 W Fml}
    {o : Option Fml} (h : Fits sem (Cfg.one T t c p o) g) :
    Fits sem (Cfg.one T t c' p o) g := by
  obtain ⟨z, h⟩ := h
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g = (Cfg.one T t c p o).part g := by
    funext i
    by_cases hi : i = .env
    · subst hi; rfl
    · exact bkp_part_one i hi
  exact ⟨z, by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

private theorem bkp_supports_nil {X : Type u} [Nominal 𝔸 X] (s : Set 𝔸) :
    Supports s (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) :=
  Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩,
    FMap.supports_empty, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    FMap.supports_empty⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bkp_move_cont {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {s : 𝔸} {z : X} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (h : Move sem σ g (.cont s z r tk) σ' g') :
    σ.out.val s = some (z, r) ∧ σ' = (σ.dropOut s).dropTok s := by
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml X) = l at h
  cases h with
  | quiet => cases hl
  | node => cases hl
  | cont ho _ _ =>
    cases hl
    exact ⟨ho, rfl⟩

theorem proof_bk_after {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (h : BkAfterCont M sem J₀ J' sd c c' τ E G F D₂ σ₂ x₁) :
    ∃ t : 𝔸, t ∈ D₂ ∧ t ∉ σ₂.pool.dom ∪ σ₂.out.dom ∧
      ∀ v, (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ)
          F)).Reach (D₂, σ₂, Sum.inl x₁) v →
        OkAt M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) t v.1 v.2.1 := by
  obtain ⟨H, hN, hsdG, hFq, D, T, t, a, p, ot, o, n, D₁, σ₁, g₁, z₀, o₁, sn₁, B, s, z, r, tk, hF, hmem,
    hsup, hr₁, hP₁, -, -, hmv, hD₂, hrL⟩ := h
  subst hD₂
  set g := (Env.liberal M sem E F).part o with hg
  have hsdD : sd ⊆ D := hsdG.trans hF.gD
  have hV := H.valid_rounds' n hsdD hsup hmem
  have hDo : Supports (↑D : Set 𝔸) o := hF.start.state
  have hDg : Supports (↑D : Set 𝔸) g :=
    supports_iff_supp.2 (hF.start.env.supp_part (Finset.Subset.refl _) hDo)
  have hfit : Fits sem (Cfg.one T t (Tree.rounds c' n (τ a)) p ot) g := bkp_fits_one hF.fit
  have hNlib : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal H.hW H.hM H.hE H.hI H.hsem hN hFq

  have hGo : (Env.goOn M sem E F (Tree.go c')).Named D :=
    (Env.Named.resume H.hW H.hM H.hE H.hI H.hsem (sd := sd) H.hcs'.resume hsdG hNlib
      fun π hπ x h => hFq π hπ x.env h).mono hF.gD
  have hok₁ := hV.runs (Env.goOn M sem E F (Tree.go c')) D
    ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o) t T ot subset_rfl
    ⟨hGo, hF.start.id, hF.start.tbl, hF.start.part, hF.start.tok,
      supports_pair (bkp_supports_nil _) (supports_pair hDg hDo)⟩ hF.stop hfit _ _ _ hr₁
  obtain ⟨hout₁, rfl⟩ := bkp_move_cont hmv
  obtain ⟨rfl, -⟩ := hok₁.out s z r hout₁
  have hsO : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some hout₁
  have hsP : s ∉ σ₁.pool.dom := Finset.disjoint_left.1 hP₁.outThr hsO
  have hDD₁ : D ⊆ D₁ := proof_bk_reach_names hr₁
  refine ⟨s, Finset.mem_union_left _ (Finset.mem_union_left _ (hDD₁ hF.start.id)), ?_, ?_⟩
  · intro hin
    rcases Finset.mem_union.1 hin with h1 | h1
    · exact hsP h1
    · exact (Finset.mem_erase.1 h1).1 rfl

  intro v hv
  set Rt : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop := fun _ _ _ => True
    with hRt
  have hLz : (Env.lazyOf M sem E G Rt F).Named D :=
    (Env.Named.lazy H.hW H.hM H.hE H.hI H.hsem (fun _ _ _ _ _ _ => trivial) hNlib
      (fun π hπ x h => hFq π hπ x.env h) fun _ _ _ => rfl).mono hF.gD
  have hst : Supports (↑D : Set 𝔸) (LzSt.start S Y g o D : LzSt 𝔸 S W Fml Y
      (LibSt 𝔸 S W Fml Y E.Q)) :=
    LzSt.supports_iff.2 ⟨bkp_supports_nil _, hDg, hDo, Finset.empty_subset _,
      Finset.empty_subset _, by simp [LzSt.start], subset_refl _,
      fun π _ => NomSepAlg.smul_emp π⟩
  have hfitL : Fits sem (Cfg.one T s (Tree.rounds c' n (τ a)) p ot)
      ((Env.lazyOf M sem E G Rt F).part
        (Sum.inl (LzSt.start S Y g o D))) := by
    show Fits sem _ (shown (LzSt.start S Y g o D))
    rw [LzSt.shown_start]
    exact hfit
  have hr := proof_bk_lazyOf_reach_mono (Rs' := Rt) (fun _ _ _ _ => trivial) (hrL.trans hv)
  exact hV.runs (Env.lazyOf M sem E G Rt F) D
    (Sum.inl (LzSt.start S Y g o D)) s T ot subset_rfl
    ⟨hLz, hF.start.id, hF.start.tbl, hF.start.part, hF.start.tok,
      fun π hπ => congrArg Sum.inl (hst π hπ)⟩ hF.stop hfitL v.1 v.2.1 v.2.2 hr

theorem proof_backOutOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    BackOutOk M sem J₀ J' sd c c' τ := by
  intro E _ G F D₂ σ₂ x₁ h v hv
  obtain ⟨t, htD, htg, hok⟩ := proof_bk_after h
  have hgone := (proof_bk_reach_gone hv htD htg).2
  refine FMap.ext_val (funext fun s => ?_)
  cases e : v.2.1.out.val s with
  | none => rfl
  | some e' =>
    exfalso
    obtain ⟨rfl, -⟩ := (hok v hv).out s e'.1 e'.2 e
    exact hgone (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some e))

theorem proof_backSafeOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    BackSafeOk M sem J₀ J' sd c c' τ := by
  intro E _ G F D₂ σ₂ x₁ h v hv
  obtain ⟨t, -, -, hok⟩ := proof_bk_after h
  intro s k w κ p hs hn
  exact (hok v hv).nofault ⟨s, _, p, hs, ThrFault.act rfl (join_emp p.1) hn⟩

theorem proof_stageBackInfOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G) :
    StageBackInfOk M sem J₀ J' sd c c' τ :=
  stageBackInfOk_of hL hTok hBH linkOk absorbOk proof_backOutOk proof_backSafeOk

end

end SSA.V76b54c82.SC.Pool
