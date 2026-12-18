module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KContGive.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3Begin
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL fitsAt_doret)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv TakeChain.nil sdDark)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i3b_supp_inr {X Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Z] (y : Z) :
    supp (𝔸 := 𝔸) (Sum.inr y : X ⊕ Z) = supp y := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => congrArg Sum.inr (supp_supports y π hπ)
  · exact supp_subset fun π hπ => Sum.inr.inj (supp_supports (Sum.inr y : X ⊕ Z) π hπ)

theorem proof_i3b_given (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {ot : Option Fml} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hpL : p ∈ Ls) {x' : A} {rp : Part 𝔸 W Fml}
    (hret : p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), rp)) {n : 𝔸}
    (hN : NotGiven M sem G F c c' τ Jr t p.1 p.2 n) :
    n ∉ (MvLbl.cont t (Sum.inr (τ x') : Y ⊕ A') rp (p.1.2.2.1.tok.val t) :
      MvLbl 𝔸 W Fml (Y ⊕ A')).given := by
  have hO := hFr.i1 p hpL
  obtain ⟨sp, hsup, hpp, htsp, hosp, hnsp, hnD, hrun⟩ := hN
  have hθn : p.2.θ n = n := hO.fixD n hnD
  have hθin : p.2.θ⁻¹ n = n := by
    have h := FinPerm.inv_apply_self p.2.θ n
    rwa [hθn] at h
  obtain ⟨-, -, -, -, -, -, hr21, -⟩ := hO.real
  have hat' := hO.fwd
  have hR : RoundPool (Sum.map id τ) (p.2.θ • p.1.2.2.1) p.2.l.2.1 := by
    rw [← hr21]; exact hat'.round
  have hlt : p.2.l.2.1.pool.val (p.2.θ t) =
      some (Tree.ret (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A))), p.2.θ • rp) := by
    rw [hR.pool (p.2.θ t), Cfg.smul_pool, FMap.smul_val_of_some p.2.θ hret]
    show some (Tree.bind (p.2.θ • (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)))
      (fun z => Tree.ret (Sum.map id τ z)), p.2.θ • rp) = _
    rw [Tree.smul_ret, Tree.ret_bind]
  obtain ⟨zl, hFl⟩ := hat'.fitL
  have hFl' : FitsAt sem p.2.l.2.1
      ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).part
        p.2.l.2.2) zl := by
    rw [hat'.st]; exact hFl

  have hstl := Step.ret (M := M) (sem := sem) (g := (Env.lazyOf M sem (Env.roundEnv M sem E F) G
    (roundRs G c τ Jr) (roundF M sem E F)).part p.2.l.2.2) hlt
  have hstL : (sys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F))).step p.2.l
      (p.2.l.1 ∪ ∅ ∪ supp zl.1, (p.2.l.2.1.dropThr (p.2.θ t)).putOut (p.2.θ t)
        (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A))) (p.2.θ • rp), p.2.l.2.2) :=
    EStep.mk hFl' hstl (Finset.disjoint_empty_left _)
  have hF1 := fitsAt_doret hlt hFl'
  have hol : ((p.2.l.2.1.dropThr (p.2.θ t)).putOut (p.2.θ t)
      (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A))) (p.2.θ • rp)).out.val (p.2.θ t) =
      some (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A)), p.2.θ • rp) := by
    simp [Cfg.putOut]
  obtain ⟨p3, g3, hp3, hg3⟩ := Cfg.cont_exists hF1.prod hol
  have hmv3 := Move.cont (sem := sem) hol hp3 hg3
  have hfit3 : Fits sem ((((p.2.l.2.1.dropThr (p.2.θ t)).putOut (p.2.θ t)
      (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A))) (p.2.θ • rp)).dropOut (p.2.θ t)).dropTok
        (p.2.θ t)) g3 :=
    ⟨zl, Cfg.bigJoin_cont hF1.prod hol hp3 hg3, hF1.agree, hF1.good,
      hF1.out.mono_right (cg_out_cont _ _)⟩
  have htk : ((p.2.l.2.1.dropThr (p.2.θ t)).putOut (p.2.θ t)
      (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A))) (p.2.θ • rp)).tok.val (p.2.θ t) =
      p.2.θ • p.1.2.2.1.tok.val t := by
    show p.2.l.2.1.tok.val (p.2.θ t) = _
    rw [hR.tok, ← Cfg.smul_tok_val]

  have hdark : (sdDark M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F)) n).step (p.2.l, p.2.PL, p.2.PT)
      ((p.2.l.1 ∪ ∅ ∪ supp zl.1, (p.2.l.2.1.dropThr (p.2.θ t)).putOut (p.2.θ t)
        (Sum.map id τ (p.2.θ • (Sum.inr x' : Y ⊕ A))) (p.2.θ • rp), p.2.l.2.2),
        p.2.PL, p.2.PT) :=
    ⟨⟨hstL, fun _ => ⟨Or.inl, fun h => h.resolve_right fun h' => h' rfl⟩,
      fun _ => ⟨Or.inl, fun h => h.resolve_right fun h' => h' rfl⟩⟩,
      fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
  have hrun' := Relation.ReflTransGen.tail hrun (Or.inl hdark)
  obtain ⟨hG, hSup, hJ⟩ := hFr.startJ p hpL
  have hle := H.prem p.1.1.D p.1.1.x p.1.1.p (hFr.sdG.trans hG) hSup hJ
  have hng := H.gc H.pe _ p.1.1.D p.1.1.D _ _ p.1.1.p p.1.1.T t p.1.1.o _ sp n
    _ _ _ _ _ _ _ _ _ _ _ _ hle (Finset.Subset.refl _) hO.start (stopOk_empty _) hO.fit0 hsup
    hpp htsp hosp hnD hnsp hrun' TakeChain.nil hmv3 hfit3 trivial
  rw [htk, H.fwd.tEq p.2.θ hat'.fixG (Sum.inr x'), cg_given_cont, hθin] at hng
  exact hng

theorem proof_i3BeginOk : I3BeginOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls Ls' r r' L₀ p p₁ pn hFr _ hLs _ _ _ hst _ x' rp hret hx hpx hD ho n hsd hN
  have hpL : p ∈ Ls := by rw [hLs]; simp
  have hng := proof_i3b_given H hFr hpL hret hN
  change n ∉ {t} ∪ (supp (Sum.inr (τ x') : Y ⊕ A') ∪ (supp rp ∪ supp (p.1.2.2.1.tok.val t))) at hng
  simp only [Finset.mem_union, Finset.mem_singleton, not_or,
    proof_i3b_supp_inr] at hng
  obtain ⟨-, hnx, hnr, hno⟩ := hng
  have hDg := (s4DGrowOk sem M E own G F Jr J sd c τ t ot u Ls r hFr p hpL).1
  obtain ⟨sp, -, -, htsp, hosp, hnsp, hnD, -⟩ := hN
  have hcs' := H.unif.hcs'
  refine ⟨sd ∪ supp (τ x') ∪ supp rp ∪ {t} ∪ (supp p.1.1.o ∪ supp (p.1.2.2.1.tok.val t)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ
    rw [hx, hcs' π (fun a ha => hπ a (by simp [ha])) (τ x'),
      smul_eq_of_fixes_supp (fun a ha => hπ a (by simp [ha]))]
  · rw [hpx]
    intro a ha
    simp [ha]
  · simp
  · rcases ho with h | h <;> rw [h] <;> intro a ha <;> simp [ha]
  · simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨⟨⟨hsd, hnx⟩, hnr⟩, fun h => hnsp (h ▸ htsp)⟩, fun h => hnsp (hosp h), hno⟩
  · rw [hD]; exact hDg hnD
  · rw [← hst.lz]
    exact Relation.ReflTransGen.refl

end

end SSA.V7f394f5c.SC.Pool
