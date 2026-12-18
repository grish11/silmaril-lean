module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEG.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEGA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt LibSt.supports_iff)
open _root_.SSA.V15c66f83.SC.Pool (supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem proof_feg_slots {X : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g g' pj : Part 𝔸 W Fml} {j : Slot 𝔸}
    {A : Finset 𝔸} (hs : σ'.slots ⊆ insert j σ.slots)
    (hp : σ'.part g' = Function.update (σ.part g') j pj) (hj : j ≠ Slot.env)
    (hpj : Disjoint (tkn pj) A) (hg' : Disjoint (tkn g') A)
    (hσ : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) :
    ∀ i ∈ σ'.slots, Disjoint (tkn (σ'.part g' i)) A := by
  intro i hi
  rw [hp]
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    exact hpj
  · rw [Function.update_of_ne hij]
    by_cases hie : i = Slot.env
    · subst hie
      exact hg'
    · rw [shA_part_ne_env σ g' g hie]
      exact hσ i ((Finset.mem_insert.1 (hs hi)).resolve_left hij)

theorem proof_feg_names_wait {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸}
    {lab : SSA.Pool.Lbl 𝔸 W Fml} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {acc : Bool}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N (.node lab) acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hne : q.1.pool ≠ FMap.empty) (hag : ∀ a ∈ D, θ a ∈ Dl → θ' a = θ a)
    (hNV : Disjoint (N.map θ'.toEmbedding) (Dl ∪ x.env.free ∪ x.wait ∪ (pre.map Prod.snd).toFinset)) :
    ∀ n ∈ (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).names,
      n ∈ (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).given ∨ n ∉ x.wait := by
  have hsem := H.back.semEq
  have hNE := H.back.named
  have hNB : N = B := fee_bsEnv_tight H.tight hbs
  subst hNB
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hbs hne
  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, -, hI⟩
  · exact absurd hp0 hne
  obtain ⟨s, hsD, -, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGD : G ⊆ D := hat.gKnown
  have hxS : Supports (↑Dl : Set 𝔸) x := supports_lzOf
    (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hGDl : G ⊆ Dl := hI.seenG.trans (LzSt.seen_subset (supports_noFree hxS))
  have hsA : ∀ a ∈ s, θ' a = θ a := fun a ha => hag a (hsD ha) (hsθ a ha)
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha =>
    (hag a (hGD ha) (by rw [hat.fixG a ha]; exact hGDl ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hsA a ha
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  set N' : Finset 𝔸 := N.map θ'.toEmbedding with hN'
  have hbs' : BsEnv sem E (x.env.pool, x.env.prod, x.env.env) N' N'
      (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)) acc
      ((θ' • o').pool, (θ' • o').prod, (θ' • o').env) := by
    have h := hbs.smul hsem hNE hθ'G
    rw [← hxo]; exact h
  obtain ⟨s0, hGs0, hs0x, -, hs0w⟩ := hI.libFix
  have hs0t : Supports (↑s0 : Set 𝔸) (x.env.pool, x.env.prod, x.env.env) := by
    obtain ⟨e1, e2, e3, -, -⟩ := LibSt.supports_iff.1 hs0x
    exact supports_pair e1 (supports_pair e2 e3)
  obtain ⟨-, hlS⟩ := hbs'.made hNE hGs0 hs0t
  have hlnY : (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).names ⊆
      s0 ∪ N' ∪ (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).given := MvLbl.supports_iff.1 hlS
  have hnames_eq : (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).names =
      (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).names := by
    simp only [MvLbl.smul_node, MvLbl.names]
  have hgiven_eq : (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).given =
      (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).given := by
    delta MvLbl.given; simp only [MvLbl.smul_node]
  intro n hn
  rw [hnames_eq] at hn
  have hn' := hlnY hn
  simp only [Finset.mem_union] at hn'
  rcases hn' with (h0 | h0) | h0
  · exact Or.inr (Finset.disjoint_left.1 hs0w h0)
  · exact Or.inr fun hw => Finset.disjoint_left.1 hNV h0
      (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
  · exact Or.inl (by rw [hgiven_eq]; exact h0)

end

end SSA.V76b54c82.SC.Pool
