module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSkel.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageLeftPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Cfg.one_tok leftOnly_resume loop_prefix_left unif_dagger_supports)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty)
open _root_.SSA.V2cf150ea.SC.Pool (ValidRuns.rounds)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_joined_noOut_sim {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W}
    (E : SSA.Pool.Env 𝔸 W Fml Y) {k k' : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (F : E.Q → Prop) :
    Sys.Sim (W3r M sem E k).joined (W3r M sem E k').joined
      (fun u v => NoOut M sem (E.resume M sem k F) u ∧ u = v) where
  step := by
    rintro u _ u' ⟨hI, rfl⟩ hs
    have htr : (sys M sem (E.resume M sem k F)).tr u u' := by
      rw [sys_resume]
      exact Sys3.apart_tr_iff.2 (Or.inl hs)
    have hI' : NoOut M sem (E.resume M sem k F) u' := fun w hw =>
      hI w (Relation.ReflTransGen.head htr hw)
    rcases hs with ha | hb
    · exact ⟨u', Or.inl ha, hI', rfl⟩
    · cases hb with
      | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
        cases hm with
        | thr hl hb' =>
          exact ⟨_, Or.inr (EMove.mk hF (RsThr.thr hl hb') hmv hfit hd), hI', rfl⟩
        | resume h1 h2 h3 =>
          cases hmv with
          | cont ho =>
            rw [hI _ (Sys.Reach.refl _)] at ho
            cases ho
  move := by
    rintro u _ b u' ⟨hI, rfl⟩ hm
    have htr : (sys M sem (E.resume M sem k F)).tr u u' := by
      rw [sys_resume]
      exact Sys3.apart_tr_iff.2 (Or.inr ⟨b, hm⟩)
    exact ⟨b, u', hm, id, fun w hw => hI w (Relation.ReflTransGen.head htr hw), rfl⟩
  bot := by
    rintro u _ ⟨-, rfl⟩ hb
    exact hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_fut_cutOff_of_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (_hds : FunSupports (↑sd : Set 𝔸) d)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (FQ BQ : E.Q → Prop)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u)
    (ht : t ∉ u.2.1.pool.dom)
    (hi : (Sys.Fut (sys M sem E)) (fun w => FQ w.2.2) (fun w => BQ w.2.2) u) :
    ∃ n : ℕ, (Sys.Fut (sys M sem E)) (fun w => FQ w.2.2) (fun w => BQ w.2.2)
      (D, Cfg.one T t (Tree.cutOff c d n a) p o, q) := by

  have hthr0 : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.dagger c a, p) := FMap.val_single_self _ _
  have htok : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    Cfg.one_tok T t _ p o
  have htbl : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).toTbl = T := rfl
  have hids : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).pool.dom ∪
      (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).out.dom ⊆ D :=
    SSA.Pool.Cfg.one_idsD16 T hK.id _ _ _
  obtain ⟨g₁, hside⟩ := SSA.Pool.split_sideD16 hthr0 hF

  have hvd : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
    ValidRuns.dagger hW hM hE hI hsem (Post := fun _ => Set.univ) (fun _ _ _ => subset_rfl) hcs hc
      hsd ha hm
  have hSound : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q) :=
    (hvd.valid hW (Finset.Subset.refl D) hK (stopOk_empty o) hF).sound

  have hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, Cfg.one T t (Tree.dagger c a) p o, q)
      (D, Cfg.one T t (Tree.ret (Sum.inr a)) p o,
        ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) := by
    have h := split_frel_of (I := Sound M sem E) (d := Tree.go c) hthr0 hF hside hids
      (Tree.ret (Sum.inr a)) (by rw [Tree.go_inr, Cfg.setThr_self hthr0]; exact hSound)
    rwa [Tree.go_inr, Cfg.setThr_self hthr0, htok, htbl] at h

  let F : E.Q → Prop := fun _ => False
  have hσ₂ : Supports (↑D : Set 𝔸) ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr (hK.known hvd.sup).pool (Finset.mem_coe.2 hK.id))
      (Finset.mem_coe.2 hK.id)) Tbl.supports_nil
  have hStart : Start (E.resume M sem (Tree.go c) F) D T t p o
      ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q) :=
    Start.resume hW hM hE hI hsem hcs.resume hsd (fun _ _ _ h => h) hK hσ₂ hside
  have hfit₁ : ∀ w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A), Fits sem (Cfg.one T t w p o) g₁ := by
    intro w
    have h := SSA.Pool.split_fitsD16 hthr0 hF hside w
    rwa [htok, htbl] at h

  have hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, Cfg.one T t (Tree.dagger (Tree.lift c) a) p o,
        ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) :=
    (validRuns_dagger_lift hW hM hE hI hsem hvd).valid hW (Finset.Subset.refl D) hStart
      (stopOk_empty _) (hfit₁ _)

  obtain ⟨n, D₁, τ₁, x₁, hrL, hR₁⟩ := loop_prefix_left (M := M) hW
    (σ₁ := Cfg.one T t (Tree.ret (Sum.inr a)) p o)
    (x := ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) (FMap.val_single_self _ _) hleft F
    (by rw [SSA.Pool.Cfg.setThr_oneD16]; exact hval) hr
  rw [SSA.Pool.Cfg.setThr_oneD16] at hrL
  obtain ⟨_, hrG, rfl⟩ := (leftOnly_resume (M := M) (sem := sem) E (k := Tree.go c)
    (k' := Tree.go c) F fun _ => rfl).reach rfl hrL
  obtain ⟨_, hrK, rfl⟩ := (leftOnly_resume (M := M) (sem := sem) E (k := Tree.go c)
    (k' := Sum.elim Tree.ret d) F fun _ => rfl).reach rfl hrL

  have hvR := ((SSA.V2cf150ea.SC.Pool.ValidRuns.rounds hW hM hE hI hsem hJ hcs hc n hsd ha hm).valid hW
    (Finset.Subset.refl D) hStart (stopOk_empty _) (hfit₁ _)).reach hrG

  have hGone : Gone t (D₁, τ₁, x₁) := by
    obtain ⟨ρ₁, hP, hJR, hsub, -, -, -⟩ := hR₁
    refine ⟨hsub (reach_names hr hK.id), ?_, ?_⟩
    · cases hτt : τ₁.pool.val t with
      | none => rfl
      | some e =>
        exfalso
        obtain ⟨c₀, hc₀, -⟩ := hP.thr (c := e.1) (p := e.2) hτt
        cases hJR with
        | mk hsp _ _ _ _ => exact ht (FMap.mem_dom_of_eq_some (hsp.pool.left hc₀))
    · exact FMap.not_mem_dom_iff.1 (by rw [hP.out_empty]; exact Finset.notMem_empty t)
  have hNo := hvR.noOut hGone

  have hSim := proof_joined_noOut_sim (M := M) (sem := sem) (A := A) E (k := Tree.go c)
    (k' := Sum.elim Tree.ret d) F
  have hrKJ := reach_resume_iff.1 hrK

  have hB := SSA.Pool.split_brelD16 (d := Sum.elim Tree.ret d) hthr0 hF hside (Finset.Subset.refl D) hids
    (Tree.rounds c n a)
  rw [htok, htbl, SSA.Pool.Cfg.setThr_oneD16] at hB

  have hfin : ∀ w : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, (sys M sem E).Reach u w →
      ∃ v w', FRelOf sem E (Sound M sem E) (Tree.go c) w v ∧
        NoOut M sem (E.resume M sem (Tree.go c) F) v ∧
        (W3r M sem E (Sum.elim Tree.ret d)).joined.Reach
          (D, Cfg.one T t (Tree.rounds c n a) p o,
            ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) v ∧
        BRel sem E (Sum.elim Tree.ret d) v w' ∧
        (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d n a) p o, q) w' ∧
        w'.2.2 = w.2.2 := by
    intro w hw
    obtain ⟨v, hv, hRv⟩ := (resume_split_sound hW).reach hR₁ hw
    obtain ⟨_, hv', hNv, rfl⟩ := hSim.reach ⟨hNo, rfl⟩ hv
    obtain ⟨w', hw', hBw⟩ := (resume_merge hW hM).reach hB (hrKJ.trans hv')
    exact ⟨v, w', hRv, hNv, hrKJ.trans hv', hBw, hw', hBw.q_eq.trans hRv.q_eq⟩
  refine ⟨n, ?_⟩
  rcases hi with ⟨w, hw, hFw, hdw⟩ | hiu | ⟨w, hw, hFw, hBw⟩
  · obtain ⟨v, w', hRv, hNv, -, hBv, hw', hq⟩ := hfin w hw
    have hdJ := hSim.div ⟨hNv, rfl⟩ ((resume_split_sound hW).div hRv hdw)
    exact Or.inl ⟨w', hw', by simp only [hq]; exact hFw, (resume_merge hW hM).div hBv hdJ⟩
  · have hiJ := hSim.inf ⟨hNo, rfl⟩ ((resume_split_sound hW).inf hR₁ hiu)
    exact Or.inr (Or.inl ((resume_merge hW hM).inf hB (Sys.Inf.of_reach hrKJ hiJ)))
  · obtain ⟨v, w', -, -, -, -, hw', hq⟩ := hfin w hw
    exact Or.inr (Or.inr ⟨w', hw', by simp only [hq]; exact hFw, by simp only [hq]; exact hBw⟩)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_stageLeftOk : StageLeftOk M sem J J' sd c c' τ := by
  intro H hle D D₁ a p hsd ha hm E₀ _ T t o q hD hK hF FQ BQ hfut
  have hFQ : ∀ w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q, FQ w.2.2 →
      (sys M sem E₀).step w w' → FQ w'.2.2 := fun w w' h hs => by
    rw [sreach_env (Relation.ReflTransGen.single hs)]
    exact h
  rcases Sys.Fut.into_or (P := fun u => t ∈ u.2.1.pool.dom) hFQ hfut with ⟨u₁, hr, ht, hf⟩ | h
  · obtain ⟨n, hn⟩ := proof_fut_cutOff_of_left H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs
      (unif_dagger_supports H) H.hc (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (H.hJ D D₁ hD hm) hK hF FQ BQ hr ht hf
    exact Or.inl (ShowsLeS.fut (LeRet.unif_cutOff_runs H hle n hsd ha hm).shows hD hK (stopOk_empty o)
      (fits_one_iff.1 hF) FQ BQ hn)
  · exact Or.inr h

end

end SSA.V76b54c82.SC.Pool
