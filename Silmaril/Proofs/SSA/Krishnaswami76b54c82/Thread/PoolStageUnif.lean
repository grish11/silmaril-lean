module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStage.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageUnif
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt.start Start.liberal liberal_part_start liberal_start)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.tight_move tight_inf tight_sim)
open _root_.SSA.Ve4af7af9.SC.Pool (libJoinF_start)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem LBdry.proof_start (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {D : Finset 𝔸}
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    {a : A} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}
    (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (hK : Start E D T t p o q) (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c' (τ a)) p o) (E.part q)) :
    LBdry M sem E F D (Machine.namesPost J₀) c' τ
      (D, Cfg.one T t (Tree.dagger c' (τ a)) p o, q) D T t a p o
      (LibSt.start S Y (E.part q) q) := by
  have hτa := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  have hj := libJoinF_start H.hW H.hE H.hI H.hM H.hsem (G := D) subset_rfl
    (hK.known (H.valid_dagger' hsd hτa (H.hτJ D a p hm)).sup) hF
  have hfit : ∀ {c₀ : Tree (thrSigF 𝔸 Fml S).R Y},
      Fits sem (Cfg.one T t c₀ p o) ((Env.liberal M sem E F).part (LibSt.start S Y (E.part q) q)) := by
    intro c₀
    rw [liberal_part_start]
    exact fits_one_iff.1 hF
  refine ⟨⟨subset_rfl, Start.liberal H.hW H.hM H.hE H.hI H.hsem hFeq hK, hSp, hfit,
    ⟨hj.base.base.libProd, ?_, Finset.disjoint_empty_right _, ?_⟩, ?_,
    Finset.disjoint_empty_right _, fun _ _ => Finset.disjoint_empty_right _,
    Finset.empty_subset _⟩, hm, ha, ⟨D, ?_, Finset.disjoint_empty_right _⟩, ⟨1, _, hj⟩⟩
  · constructor <;> simp [LibSt.start, Tbl.nil, FMap.dom_empty]
  · obtain ⟨s₀, -, h2, h3, h4⟩ := hj.base.base.free
    exact ⟨s₀, h2, h3, h4⟩
  · simp [LibSt.start, FMap.dom_empty]
  · exact Cfg.supports_iff.2 ⟨hK.tbl,
      FMap.supports_single (Finset.mem_coe.2 hK.id) (supports_pair hτa (supports_iff_supp.2 hK.part)),
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
      supports_tokOne (Finset.mem_coe.2 hK.id) fun Q hQ => supports_iff_supp.2 (hK.tok Q hQ)⟩

theorem proof_unif_infs_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hS : StageInfOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D₁ (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  have hsd₁ : sd ⊆ D₁ := hsd.trans hD
  have ha₁ := ha.mono (Finset.coe_subset.2 hD)
  have hm₁ : (a, p) ∈ Machine.namesPost J₀ D₁ := H.hJ D D₁ hD hm
  have hτa₁ := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd₁ ha₁

  have hKt : Start (SSA.Vc314fd3e.SC.Pool.Env.tight E) D₁ T t p o q := ⟨(SSA.Vc314fd3e.SC.Pool.Env.Named.tight hK.env), hK.id, hK.tbl, hK.part, hK.tok, hK.state⟩
  have hit : (sys M sem (SSA.Vc314fd3e.SC.Pool.Env.tight E)).Inf (D₁, Cfg.one T t (Tree.dagger c a) p o, q) :=
    (tight_sim E hK.env).inf ⟨rfl, subset_rfl⟩ hi

  have hil : (sys M sem (SSA.SC.Pool.Env.liberal M sem (SSA.Vc314fd3e.SC.Pool.Env.tight E) fun _ => False)).Inf
      (D₁, Cfg.one T t (Tree.dagger c a) p o, LibSt.start S Y ((SSA.Vc314fd3e.SC.Pool.Env.tight E).part q) q) :=
    (liberal_start (E := (SSA.Vc314fd3e.SC.Pool.Env.tight E)) (F := fun _ => False)).inf rfl hit
  have hB := LBdry.proof_start (E := (SSA.Vc314fd3e.SC.Pool.Env.tight E)) (F := fun _ => False) H (fun _ _ _ h => h) hsd₁ ha₁ hm₁
    hKt hSp (fits_one_iff.1 hF)
  have hr := infs_of_stage hS H hJ₀ hle (SSA.Vc314fd3e.SC.Pool.Env.Named.tight hK.env) hsd₁ (fun _ _ _ _ _ _ h => Env.tight_move h)
    hB hil
  exact tight_inf H.hW H.hE H.hsem
    (hK.known (H.valid_dagger' hsd₁ hτa₁ (H.hτJ D₁ a p hm₁)).sup) hr

end

end SSA.V76b54c82.SC.Pool

namespace SSA.V76b54c82.Sys

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys
open _root_.SSA.Sys (Div)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Div.proof_live_or_bot {St : Type*} {S : Sys St} {s : St} (h : S.Div s) :
    (SSA.V6807f849.Sys.live S).Inf s ∨ ∃ s', S.Reach s s' ∧ S.bot s' := by
  by_cases hb : ∃ s', S.SReach s s' ∧ S.bot s'
  · obtain ⟨s', hr, hb'⟩ := hb
    exact Or.inr ⟨s', hr.reach, hb'⟩
  · refine Or.inl ⟨fun x => S.Div x ∧ ¬ ∃ s', S.SReach x s' ∧ S.bot s', ⟨h, hb⟩, ?_⟩
    rintro x ⟨hx, hnb⟩
    rcases hx.unfold with hbx | ⟨x', hst, hx'⟩
    · exact (hnb ⟨x, Relation.ReflTransGen.refl, hbx⟩).elim
    · exact ⟨x, x', Sys.Reach.refl x, Or.inr ⟨rfl, hst⟩, hx', fun ⟨s', hr, hb'⟩ =>
        hnb ⟨s', Relation.ReflTransGen.head hst hr, hb'⟩⟩

end

end SSA.V76b54c82.Sys

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt.start liberal_start)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.tight_move tightRel_start tight_back_sim tight_sim)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_unif_divAt_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hS : StageDivOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D₁ (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' := by
  obtain ⟨D', σ', hr, hd'⟩ := hd
  have hsd₁ : sd ⊆ D₁ := hsd.trans hD
  have ha₁ := ha.mono (Finset.coe_subset.2 hD)
  have hm₁ : (a, p) ∈ Machine.namesPost J₀ D₁ := H.hJ D D₁ hD hm
  have hτa₁ := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd₁ ha₁
  have hsc' := (H.valid_dagger' hsd₁ hτa₁ (H.hτJ D₁ a p hm₁)).sup
  have hKc' : Known E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := hK.known hsc'

  let Hh : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ q₁ = π • q'
  have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q₁, Hh q₁ → Hh (π • q₁) := by
    rintro π hπ _ ⟨ρ, hρ, rfl⟩
    exact ⟨π * ρ, fun a ha => by
      rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
  have hHq' : Hh q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
  obtain ⟨bh, -, hr₀⟩ := halt_reach (H := Hh) hr hHq'
  have hd₀ : (sys M sem (E.halt Hh)).Div (D', σ', (q', true)) := halt_div true hd'
  have hNh : (E.halt Hh).Named D₁ := hK.env.halt hH
  have hKh : Start (E.halt Hh) D₁ T t p o (q, bh) :=
    ⟨hNh, hK.id, hK.tbl, hK.part, hK.tok, fun π hπ => Prod.ext (hK.state π hπ) rfl⟩
  have hKht : Start (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh)) D₁ T t p o (q, bh) :=
    ⟨(SSA.Vc314fd3e.SC.Pool.Env.Named.tight hNh), hKh.id, hKh.tbl, hKh.part, hKh.tok, hKh.state⟩

  obtain ⟨v', hrv, hv2, hv1⟩ := (tight_sim (M := M) (sem := sem) (E.halt Hh) hNh).reach
    (u := (D₁, Cfg.one T t (Tree.dagger c a) p o, (q, bh))) ⟨rfl, subset_rfl⟩ hr₀
  have hdv' : (sys M sem (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh))).Div v' :=
    (tight_sim (M := M) (sem := sem) (E.halt Hh) hNh).div ⟨hv2, hv1⟩ hd₀

  let FF : (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh)).Q → Prop := fun x => x.2 = true ∧ Hh x.1
  have hFF : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ x, FF x → FF (π • x) :=
    fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩
  have hLS := liberal_start (M := M) (sem := sem) (E := (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh))) (F := FF)
  obtain ⟨w, hrw, hw⟩ := hLS.reach
    (v := (D₁, Cfg.one T t (Tree.dagger c a) p o,
      LibSt.start S Y ((SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh)).part (q, bh)) (q, bh))) rfl hrv
  have hdw := hLS.div hw hdv'
  have hFw : FF w.2.2.env := by
    rw [hw]
    show FF v'.2.2
    rw [show v'.2.2 = (q', true) from congrArg Prod.snd hv2]
    exact ⟨rfl, hHq'⟩
  have hfut : LibFut M sem (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh)) FF w := by
    rcases SSA.V76b54c82.Sys.Div.proof_live_or_bot hdw with h | ⟨s', h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨s', h1, Or.inl h2⟩
  have hB := LBdry.proof_start (E := (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh))) (F := FF) H hFF hsd₁ ha₁ hm₁ hKht hSp
    (fits_one_iff.1 hF)
  obtain ⟨u₁, hru₁, ⟨-, ρ, hρ, hq₁⟩, hdu₁⟩ :=
    divF_of_stage hS H hJ₀ hle (E := (SSA.Vc314fd3e.SC.Pool.Env.tight (E.halt Hh))) (G := D₁) (F := FF) (SSA.Vc314fd3e.SC.Pool.Env.Named.tight hNh) hsd₁
      (fun _ _ _ _ _ _ h => Env.tight_move h) hFF
      (fun x hx _ _ _ _ _ hm => by
        obtain ⟨_, h1⟩ := hm.2
        exact Bool.noConfusion (hx.1.symm.trans h1.1))
      (fun _ _ _ _ _ hm => by
        obtain ⟨_, h1⟩ := hm.2
        exact Bool.noConfusion h1.2.1)
      hB ⟨w, hrw, hFw, hfut⟩

  have hTB := tight_back_sim (M := M) H.hW H.hE H.hsem hNh
  obtain ⟨u, hru, hR⟩ := hTB.reach (tightRel_start (hKh.known hsc')) hru₁
  have hdu := hTB.div hR hdu₁
  obtain ⟨-, -, π, hπ, hu⟩ := hR

  obtain ⟨_, hr'', rfl⟩ := (halt_sim (M := M) (sem := sem) Hh).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hru
  have hdE := (halt_sim (M := M) (sem := sem) Hh).div
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hdu
  have hq : u.2.2.1 = (π * ρ) • q' := by
    rw [hu]
    show π • u₁.2.2.1 = _
    rw [show u₁.2.2.1 = ρ • q' from hq₁, mul_smul]
  rw [hq] at hr'' hdE
  exact DivAt.rename H.hE H.hsem hKc'
    (fun a ha => by rw [FinPerm.mul_apply, hρ a ha, hπ a ha]) ⟨_, _, hr'', hdE⟩

theorem LeRet.proof_unif_runs_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hSI : StageInfOk M sem J₀ J' sd c c' τ) (hSD : StageDivOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have hfin := showsFin_unif_runs H hle hsd ha hm
  have hτa := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  refine ⟨H.valid_dagger hsd ha hm, H.valid_dagger' hsd hτa (H.hτJ D a p hm),
    ⟨hfin.ends, hfin.covers, ?_, ?_⟩, ?_⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' hd
    exact proof_unif_divAt_of_stage H hJ₀ hSD hle hsd ha hm hD hK hSp hF q' hd
  · intro E _ D₁ q t T o hD hK hSp hF hi
    exact proof_unif_infs_of_stage H hJ₀ hSI hle hsd ha hm hD hK hSp hF hi
  · intro E _ D₁ q t T o hD hK hSp hF q' hs
    obtain ⟨n, hs'⟩ := stuck_cut (fun x => Tree.dagger c' (τ x)) hs
    exact (LeRet.unif_cutOff_runs H hle n hsd ha hm).stuck
      E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs'

theorem EquivRet.proof_unif_runs_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hSI : StageInfOk M sem J₀ J' sd c c' τ) (hSD : StageDivOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  ⟨LeRet.proof_unif_runs_of_stage H hJ₀ hSI hSD (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRet.unif'_runs H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end

end SSA.V76b54c82.SC.Pool
