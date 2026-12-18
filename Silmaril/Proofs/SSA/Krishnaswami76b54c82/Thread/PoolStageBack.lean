module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorb.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBack.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStagePrefix.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBack
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start LzSt.supports_iff)
open _root_.SSA.Vc314fd3e.SC.Pool (PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.Named.lazy Env.lazyOf LzSt.shown_start LzThr LzThr.cont_start)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_inf libJoinF_move libJoinF_reach)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bk_part_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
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
private theorem bk_fitsAt_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g z : Part 𝔸 W Fml}
    {o : Option Fml} (h : FitsAt sem (Cfg.one T t c p o) g z) :
    FitsAt sem (Cfg.one T t c' p o) g z := by
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g = (Cfg.one T t c p o).part g := by
    funext i
    by_cases hi : i = .env
    · subst hi; rfl
    · exact bk_part_one i hi
  exact ⟨by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

private theorem bk_supports_one {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {E : SSA.Pool.Env 𝔸 W Fml X}
    [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml}
    {o : Option Fml} {q : E.Q} (h : Start E D T t p o q) {c : Tree (thrSigF 𝔸 Fml S).R X'}
    (hc : Supports (↑D : Set 𝔸) c) : Supports (↑D : Set 𝔸) (Cfg.one T t c p o) :=
  Cfg.supports_iff.2 ⟨h.tbl,
    FMap.supports_single (Finset.mem_coe.2 h.id) (supports_pair hc (supports_iff_supp.2 h.part)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    supports_tokOne (Finset.mem_coe.2 h.id) fun Q hQ => supports_iff_supp.2 (h.tok Q hQ)⟩

private theorem bk_supports_nil {X : Type u} [Nominal 𝔸 X] (s : Set 𝔸) :
    Supports s (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) :=
  Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩,
    FMap.supports_empty, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    FMap.supports_empty⟩

private theorem bk_supports_one_tree {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {s : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'}
    (h : Supports (↑s : Set 𝔸) (Cfg.one T t c p o)) (hc : Supports (↑s : Set 𝔸) c') :
    Supports (↑s : Set 𝔸) (Cfg.one T t c' p o) := by
  obtain ⟨hts, -, hpp⟩ := Cfg.supports_thr h (FMap.val_single_self _ _)
  obtain ⟨hT, -, -, -, htk⟩ := Cfg.supports_iff.1 h
  exact Cfg.supports_iff.2 ⟨hT, FMap.supports_single (Finset.mem_coe.2 hts)
    (supports_pair hc (supports_iff_supp.2 hpp)), FMap.supports_empty,
    fun π _ => NomSepAlg.smul_emp π, htk⟩

omit [Infinite 𝔸] in
private theorem bk_supports_inr {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {s : Set 𝔸} {b : X'}
    (h : Supports s (Tree.ret (Sum.inr b) : Tree (thrSigF 𝔸 Fml S).R (X ⊕ X'))) :
    Supports s b := fun π hπ => by
  have := Tree.ret_inj ((Tree.smul_ret π _).symm.trans (h π hπ))
  rw [Sum.smul_inr] at this
  exact Sum.inr_injective this

omit [Infinite 𝔸] in
private theorem bk_supports_ret {X : Type u} [Nominal 𝔸 X] {s : Set 𝔸} {b : X}
    (h : Supports s b) : Supports s (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R X) := fun π hπ => by
  rw [Tree.smul_ret, h π hπ]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bk_move_cont {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {s : 𝔸} {z : X} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (h : Move sem σ g (.cont s z r tk) σ' g') :
    σ.out.val s = some (z, r) ∧ tk = σ.tok.val s ∧ σ' = (σ.dropOut s).dropTok s := by
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml X) = l at h
  cases h with
  | quiet => cases hl
  | node => cases hl
  | cont ho _ _ =>
    cases hl
    exact ⟨ho, rfl, rfl⟩

theorem proof_bk_cont_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')} {g z₀ : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn B : Finset 𝔸} {s : 𝔸} {z : Y ⊕ A'} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hF : FitsAt sem σ g z₀)
    (hm : LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B B
      (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (shown x₁)) (hfit : Fits sem σ' (shown x₁))
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1)) :
    Known (Env.lazyOf M sem E G Rs F) (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1) σ'
      (Sum.inl x₁) := by
  obtain ⟨-, u, -, -, -, hwait, -, -, -, hseen, -, -⟩ := LzThr.cont_start hm
  obtain ⟨ho, htk, -⟩ := bk_move_cont hmv

  have hnames : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ →
      (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml (Y ⊕ A')).names ⊆ s₀ := by
    intro s₀ hs₀
    obtain ⟨h1, h2, h3⟩ := Cfg.supports_out hs₀ ho
    have h4 : supp (𝔸 := 𝔸) tk ⊆ s₀ := by
      rw [htk]
      cases ht : σ.tok.val s with
      | none => rw [supp_none]; exact Finset.empty_subset _
      | some Q => rw [supp_some]; exact (Cfg.supports_tok hs₀ ht).2
    show {s} ∪ (supp z ∪ (supp r ∪ supp tk)) ⊆ s₀
    exact Finset.union_subset (Finset.singleton_subset_iff.2 h1)
      (Finset.union_subset h2 (Finset.union_subset h3 h4))
  obtain ⟨s₀, hs₀, hs₀f⟩ := hP.conf
  have hnD := hnames D hP.known.pool
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have e := LzSt.shown_start (S := S) (Y := Y) (W := W) (Fml := Fml) g o sn
  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) false
      (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ', Sum.inl x₁) := by
    refine EMove.mk (z := z₀) (l := .cont s z r tk) ?_ ?_ ?_ hfit hd
    · show FitsAt sem σ (shown (LzSt.start S Y g o sn)) z₀
      rw [e]; exact hF
    · refine ⟨Or.inl ⟨hm, fun h => absurd h Bool.false_ne_true, ?_⟩, ?_, ?_, ?_, ?_⟩
      · exact hs₀f.mono_left (hnames s₀ hs₀)
      · show Disjoint _ (∅ : Finset 𝔸)
        exact Finset.disjoint_empty_right _
      · rw [hwait]
        exact (hBD.symm.mono_left hnD)
      · rw [hseen]
        exact Finset.subset_union_right.trans Finset.subset_union_left
      · intro a p h
        cases h
    · show Move sem σ (shown (LzSt.start S Y g o sn)) _ σ' (shown x₁)
      rw [e]; exact hmv
  exact Known.move hP.known hmove

theorem proof_bk_libJoinF_marked (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) {π : FinPerm 𝔸}
    {v m₁ m₂ v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinF M sem E G π v u m)
    (hr₁ : (sys M sem (Env.liberal M sem E fun _ => False)).Reach v m₁)
    (hm : (sys M sem (Env.liberal M sem E fun _ => False)).move m₁ true m₂)
    (hr₂ : (sys M sem (Env.liberal M sem E fun _ => False)).Reach m₂ v') :
    ∃ (ua ub u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (π' : FinPerm 𝔸) (m' : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach u ua ∧ (sys M sem E).move ua true ub ∧ (sys M sem E).Reach ub u' ∧
      LibJoinF M sem E G π' v' u' m' := by
  obtain ⟨π₁, ua, ma, hra, hJa⟩ :=
    libJoinF_reach hW hE hI hM hL hsem hTok hN (fun _ => False) h hr₁
  obtain ⟨π₂, ub, mb, hs | hs, hJb⟩ :=
    libJoinF_move hW hE hI hM hL hsem hTok hN (fun _ => False) hJa hm
  · exact (hs.1 rfl).elim
  obtain ⟨π₃, u', m', hrb, hJ⟩ :=
    libJoinF_reach hW hE hI hM hL hsem hTok hN (fun _ => False) hJb hr₂
  exact ⟨ua, ub, u', π₃, m', hra, hs, hrb, hJ⟩

theorem proof_bk_rsOf_smul {J₀ : Set (A × Part 𝔸 W Fml)} {sd G : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hτs : FunSupports (↑sd : Set 𝔸) τ) (hsdG : sd ⊆ G)
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z' : Y ⊕ A') (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : RsOf G (Machine.namesPost J₀) c τ z' r u) :
    RsOf G (Machine.namesPost J₀) c τ (π • z') (π • r) (π • u) := by
  obtain ⟨z, π₀, ⟨D, hGD, hz⟩, rfl, hfix, rfl⟩ := h
  have hπsd : ∀ a ∈ (↑sd : Set 𝔸), π a = a := fun a ha => hπ a (hsdG (Finset.mem_coe.1 ha))
  refine ⟨π • z, π * π₀ * π⁻¹, ⟨D.map π.toEmbedding, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    refine FinPerm.mem_map.2 ?_
    rw [FinPerm.inv_apply_of_fixes (hπ a ha)]
    exact hGD ha
  · cases z with
    | inl y =>
      rw [Sum.smul_inl]
      trivial
    | inr x =>
      rw [Sum.smul_inr]
      obtain ⟨h1, h2⟩ := hz
      refine ⟨hJ₀ π (fun a ha => hπ a (hsdG ha)) x r h1, ?_⟩
      intro a ha
      exact FinPerm.mem_map.2 (h2 (mem_supp_smul.1 ha))
  · cases z with
    | inl y => rfl
    | inr x =>
      show Sum.inr (τ (π • x)) = π • Sum.inr (τ x)
      rw [Sum.smul_inr, hτs π hπsd x]
  · intro a ha
    have hinv : ∀ b, π₀ b = b → (π * π₀ * π⁻¹) (π b) = π b := fun b hb => by
      simp [hb]
    simp only [Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · have := hinv a (hfix a (by simp [ha]))
      rwa [hπ a ha] at this
    · have hb := mem_supp_smul.1 ha
      have := hinv (π⁻¹ a) (hfix _ (by simp [hb]))
      rwa [FinPerm.apply_inv_self] at this
    · have hb := mem_supp_smul.1 ha
      have := hinv (π⁻¹ a) (hfix _ (by simp [hb]))
      rwa [FinPerm.apply_inv_self] at this
  · show π • π₀ • Tree.go c z = (π * π₀ * π⁻¹) • Sum.elim Tree.ret (Tree.dagger c) (π • z)
    rw [← FunSupports.resume hcs π hπsd z, smul_smul, smul_smul, inv_mul_cancel_right]

theorem proof_bk_lazyOf_named {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hsdG : sd ⊆ G)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F).Named G :=
  Env.Named.lazy H.hW H.hM H.hE H.hI H.hsem (proof_bk_rsOf_smul hJ₀ H.hcs H.hτs hsdG)
    (Env.Named.liberal H.hW H.hM H.hE H.hI H.hsem hN hFeq)
    (fun π hπ x h => hFeq π hπ x.env h) (fun _ _ _ => rfl)

theorem proof_bk_preStart {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hsdG : sd ⊆ G)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q} (n : ℕ)
    (hF : LFirst M sem E F G D T t p ot o)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hconf : ∃ s₀ : Finset 𝔸,
      Supports (↑s₀ : Set 𝔸) (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
      Disjoint s₀ o.free) :
    PreStart M sem E G (RsOf G (Machine.namesPost J₀) c τ) F D
        (Cfg.one T t (Tree.rounds c' n (τ a)) p ot) ((Env.liberal M sem E F).part o) o D ∧
      PreOut (Cfg.one T t (Tree.rounds c' n (τ a)) p ot : Cfg 𝔸 S W Fml (Y ⊕ A')) o := by
  set g := (Env.liberal M sem E F).part o with hg
  have hsdD : sd ⊆ D := hsdG.trans hF.gD
  have hDo : Supports (↑D : Set 𝔸) o := hF.start.state
  have hDg : Supports (↑D : Set 𝔸) g :=
    supports_iff_supp.2 (hF.start.env.supp_part (Finset.Subset.refl _) hDo)
  have hDa : Supports (↑D : Set 𝔸) a := fun π hπ =>
    Tree.ret_inj ((Tree.smul_ret π a).symm.trans (ha π hπ))
  have hDτa : Supports (↑D : Set 𝔸) (τ a) := H.hτs.apply_of hsdD hDa
  have hDr : Supports (↑D : Set 𝔸) (Tree.rounds c' n (τ a)) :=
    (funSupports_rounds H.hcs' n).apply_of hsdD hDτa
  have hst : Supports (↑D : Set 𝔸) (LzSt.start S Y g o D : LzSt 𝔸 S W Fml Y
      (LibSt 𝔸 S W Fml Y E.Q)) :=
    LzSt.supports_iff.2 ⟨bk_supports_nil _, hDg, hDo, Finset.empty_subset _,
      Finset.empty_subset _, by simp [LzSt.start], subset_refl _,
      fun π _ => NomSepAlg.smul_emp π⟩
  have hK : Known (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F) D
      (Cfg.one T t (Tree.rounds c' n (τ a)) p ot) (Sum.inl (LzSt.start S Y g o D)) :=
    ⟨(proof_bk_lazyOf_named H hJ₀ hN hsdG hFeq).mono hF.gD, bk_supports_one hF.start hDr,
      fun π hπ => congrArg Sum.inl (hst π hπ)⟩
  have hthr := hF.thr
  simp only [Finset.mem_union, not_or] at hthr
  obtain ⟨⟨hto, htoo⟩, htp⟩ := hthr
  have hpd : (Cfg.one T t (Tree.rounds c' n (τ a)) p ot :
      Cfg 𝔸 S W Fml (Y ⊕ A')).pool.dom = {t} := FMap.dom_single _ _
  have hod : (Cfg.one T t (Tree.rounds c' n (τ a)) p ot :
      Cfg 𝔸 S W Fml (Y ⊕ A')).out.dom = ∅ := rfl
  have htd : (Cfg.one T t (Tree.rounds c' n (τ a)) p ot :
      Cfg 𝔸 S W Fml (Y ⊕ A')).tok.dom ⊆ {t} := by
    show (tokOne t ot).dom ⊆ {t}
    cases ot <;> simp [tokOne]
  obtain ⟨s₀, hs₀, hs₀f⟩ := hconf
  have hτa₀ : Supports (↑s₀ : Set 𝔸) (τ a) := fun π hπ =>
    Tree.ret_inj ((Tree.smul_ret π (τ a)).symm.trans
      ((Cfg.supports_thr hs₀ (FMap.val_single_self _ _)).2.1 π hπ))
  have hsub : (↑s₀ : Set 𝔸) ⊆ ↑(s₀ ∪ sd) := Finset.coe_subset.2 Finset.subset_union_left
  have hr₀ : Supports (↑(s₀ ∪ sd) : Set 𝔸) (Tree.rounds c' n (τ a)) :=
    (funSupports_rounds H.hcs' n).apply_of Finset.subset_union_right (hτa₀.mono hsub)
  refine ⟨
    { known := hK
      seen := ⟨subset_rfl, hF.gD, hDo, hDg⟩
      libProd := hF.lib.prod
      conf := ⟨s₀ ∪ sd, bk_supports_one_tree (hs₀.mono hsub) hr₀,
        Finset.disjoint_union_left.2 ⟨hs₀f, hF.lib.gFree.mono_left hsdG⟩⟩
      libConf := hF.lib.conf
      outThr := by rw [hod]; exact Finset.disjoint_empty_left _
      libThr := by rw [hpd]; exact Finset.disjoint_singleton_right.2 hto
      libTok := by
        refine Finset.disjoint_of_subset_left htd (Finset.disjoint_singleton_left.2 ?_)
        simp only [Finset.mem_union, not_or]; exact ⟨hto, htoo⟩
      libPrivThr := by rw [hpd]; exact Finset.disjoint_singleton_right.2 htp
      libOld := hF.lib.old
      tkFree := hF.tkFree
      gFree := hF.lib.gFree
      oldTok := fun z hz => hF.oldTok z (bk_fitsAt_one hz)
      apart := by
        rw [hpd, hod, Finset.union_empty]
        exact Finset.disjoint_singleton_left.2 hF.thr }, ?_⟩
  show Disjoint (Cfg.one T t (Tree.rounds c' n (τ a)) p ot :
    Cfg 𝔸 S W Fml (Y ⊕ A')).pool.dom o.pool.out.dom
  rw [hpd]
  exact Finset.disjoint_singleton_left.2 htoo

theorem proof_stageBackInfOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G)
    (hlink : LinkOk M sem J₀ J' sd c c' τ) (habs : AbsorbOk M sem J₀ J' sd c c' τ)
    (hout : BackOutOk M sem J₀ J' sd c c' τ) (hsafe : BackSafeOk M sem J₀ J' sd c c' τ) :
    StageBackInfOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ _hle E _ G hN hsdG hT s D T t a p ot o n hB hi
  obtain ⟨own, hBk⟩ := hBH E G hN hsdG hT
  have hF := hB.first
  obtain ⟨hP0, hO0⟩ := proof_bk_preStart (c := c) H hJ₀ hN hsdG (fun _ _ _ h => h) n hF hB.sup hB.conf
  obtain ⟨π₀, m₀, hj₀⟩ := hB.link
  have hj₀' : LibJoinF M sem E G π₀
      (D, Cfg.one T t (Tree.bind (Tree.rounds c' n (τ a)) (Tree.go c')) p ot, o) s m₀ := by
    rw [Tree.rounds_go]; exact hj₀
  have htD : t ∈ D := hF.start.id
  have hfit0 : Fits sem (Cfg.one T t (Tree.bind (Tree.rounds c' n (τ a)) (Tree.go c')) p ot)
      ((Env.liberal M sem E fun _ => False).part o) :=
    let ⟨z, hz⟩ := hF.fit; ⟨z, bk_fitsAt_one hz⟩
  rcases lazy_prefix H.hW H.hI H.hM hN (Tree.go c') hP0 rfl hO0 hi with hinf |
    ⟨D₁, σ₁, σ₂, g₁, z₀, o₁, sn₁, B, s', z, r, tk, x₁, hr₁, hmk, hP₁, hg₁, hO₁, hFat, hthr, hmv,
      hfit, hd, hi₂, hrL⟩
  ·
    exact Or.inl (libJoinF_inf H.hW H.hE H.hI H.hM hL H.hsem hTok hN hj₀'
      (merge_inf H.hW H.hM htD hfit0 hinf))

  have hK₂ := proof_bk_cont_known hP₁ hFat hthr hmv hfit hd
  have hBS := PreStart.backStart hBk hP₁ hFat hthr hmv hfit hd hK₂
  have hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z,
      Tree.go c' (π • z) = π • Tree.go c' z :=
    fun π hπ z => (FunSupports.resume H.hcs' π
      (fun a ha => hπ a (hsdG (Finset.mem_coe.1 ha))) z).symm
  have hlo : Disjoint σ₂.pool.dom x₁.env.pool.out.dom := by
    obtain ⟨-, -, -, -, henv, -⟩ := LzThr.cont_start hthr
    obtain ⟨-, -, rfl⟩ := bk_move_cont hmv
    rw [henv]
    exact hO₁
  have hAC : BkAfterCont M sem J₀ J' sd c c' τ E G (fun _ => False)
      (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1) σ₂ x₁ :=
    ⟨H, hN, hsdG, fun _ _ _ h => h, D, T, t, a, p, ot, o, n, D₁, σ₁, g₁, z₀, o₁, sn₁, B, s', z, r, tk, hF, hB.mem,
      hB.sup, hr₁, hP₁, hFat, hthr, hmv, rfl, hrL⟩
  have hout₂ := hout E G (fun _ => False) _ σ₂ x₁ hAC
  obtain ⟨bs, x', hpr, hLB, hKx, hfree, hok, hinf'⟩ :=
    back_inf_start_ok hBk hdz hBS hlo hi₂ hout₂ (hsafe E G (fun _ => False) _ σ₂ x₁ hAC)

  obtain ⟨z₃, j, -, hz₃, hpool, hLF, hmem, hsup, hconf⟩ :=
    hlink H hJ₀ E own G (fun _ => False) hBk hsdG (fun _ _ _ h => h) D₁ σ₁ σ₂ g₁ z₀ o₁ sn₁ B
      s' z r tk x₁ bs x' ∅ hP₁ hO₁ hFat hthr hmv hfit hd hK₂ (hout₂ _ (Sys.Reach.refl _)) hpr hLB
      hKx hfree hok
  have hKx' := hKx
  rw [hpool] at hinf' hKx'
  have hinf₃ := inf_more H.hW H.hE H.hsem hKx' j hinf'
  subst hz₃
  cases z₃ with
  | inl y =>

    obtain ⟨u₁, hru, hBR⟩ := merge_reach H.hW H.hM (fun _ => False) htD hfit0 hr₁
    obtain ⟨π₁, s₁, m₁, hrs, hLJ⟩ :=
      libJoinF_reach H.hW H.hE H.hI H.hM hL H.hsem hTok hN (fun _ => False) hj₀' hru
    obtain ⟨π₃, m₃, hLJ₃⟩ :=
      habs H E own G (fun _ => False) hBk hsdG (fun _ _ _ h => h) D₁ σ₁ σ₂ g₁ z₀ o₁ sn₁ B s'
        _ r tk x₁ bs x' j u₁ s₁ π₁ m₁ hP₁ hO₁ hg₁ hFat hthr hmv hfit hd hK₂
        (hout₂ _ (Sys.Reach.refl _)) hpr hLB hKx hfree hok hBR hLJ
    exact Or.inl (Sys.Inf.of_reach hrs
      (libJoinF_inf H.hW H.hE H.hI H.hM hL H.hsem hTok hN hLJ₃ hinf₃))
  | inr a₃ =>

    obtain ⟨m₁, m₂, hrm₁, hmm, hrm₂⟩ := hmk ⟨τ a₃, rfl⟩
    obtain ⟨ua, ub, u₁, hra, hmab, hrb, hBR⟩ :=
      merge_reach_marked H.hW H.hM htD hfit0 hrm₁ hmm hrm₂
    obtain ⟨sa, sb, s₁, π₁, m₁', hrsa, hmsab, hrsb, hLJ⟩ :=
      proof_bk_libJoinF_marked H.hW H.hE H.hI H.hM hL H.hsem hTok hN hj₀' hra hmab hrb
    obtain ⟨π₃, m₃, hLJ₃⟩ :=
      habs H E own G (fun _ => False) hBk hsdG (fun _ _ _ h => h) D₁ σ₁ σ₂ g₁ z₀ o₁ sn₁ B s'
        _ r tk x₁ bs x' j u₁ s₁ π₁ m₁' hP₁ hO₁ hg₁ hFat hthr hmv hfit hd hK₂
        (hout₂ _ (Sys.Reach.refl _)) hpr hLB hKx hfree hok hBR hLJ
    obtain ⟨s₀, hs₀, hs₀f⟩ := hconf
    refine Or.inr ⟨sa, sb, s₁, _, σ₂.toTbl, s', a₃, r, tk, x', hrsa, hmsab, hrsb,
      ⟨hLF, hmem, ?_, ⟨s₀, ?_, hs₀f⟩, ⟨π₃, m₃, hLJ₃⟩⟩, hinf₃⟩
    · exact bk_supports_ret (bk_supports_inr hsup)
    · exact bk_supports_one_tree hs₀ (bk_supports_ret (bk_supports_inr
        (Cfg.supports_thr hs₀ (FMap.val_single_self _ _)).2.1))

end

end SSA.V76b54c82.SC.Pool
