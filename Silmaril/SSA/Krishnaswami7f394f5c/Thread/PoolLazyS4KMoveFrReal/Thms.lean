module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrReal.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrReal

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd)
open _root_.SSA.V76b54c82.SC.Pool (RdL S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} {t : 𝔸} {ot : Option Fml}

theorem mfrP_map {Ls : List (RdL M sem E G F c τ Jr)} {j : ℕ} (hj : j < Ls.length) :
    mfrP (Ls.map Prod.fst) j = Ls[j].1.2.2.1.pool.dom :=
  proof_mfrP_map hj

theorem mfr_ne_empty {β : Type u} {m : FMap 𝔸 β} {a : 𝔸} (h : a ∈ m.dom) : m ≠ FMap.empty :=
  proof_mfr_ne_empty h

theorem mfr_empty {β : Type u} {m : FMap 𝔸 β} (h : ∀ a, a ∉ m.dom) : m = FMap.empty :=
  proof_mfr_empty h

theorem mfr_forall₂_idx {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') :
    ∀ (i : ℕ) (hi : i < L.length) (hi' : i < L'.length), R L[i] L'[i] :=
  proof_mfr_forall₂_idx h

theorem mfr_P_forall₂ {Q : Type u} {L L' : List (Rd 𝔸 S W Fml Y A Q)}
    (h : List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A Q => e'.2.2.1.pool = e.2.2.1.pool) L L') :
    ∀ j, mfrP L' j = mfrP L j :=
  proof_mfr_P_forall₂ h

theorem mfr_later_old {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) (i : ℕ) (hi : i < Ls.length) (a : 𝔸) :
    a ∈ Ls[i].2.r.2.2.1.pool.dom ↔ (∃ j < Ls.length, i < j ∧ a ∈ mfrP (Ls.map Prod.fst) j) ∨
      (a = t ∧ ∀ j < Ls.length, t ∉ mfrP (Ls.map Prod.fst) j) :=
  proof_mfr_later_old hfr i hi a

theorem mfr_fr' {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hsd : sd ⊆ G) (hA : MfrAfter sem M E G F J c t ot rs u' (Ps.map Prod.fst) (Ps.map Prod.fst))
    (hlater : ∀ (i : ℕ) (hi : i < Ps.length) (a : 𝔸), a ∈ Ps[i].2.2.2.1.pool.dom ↔
      (∃ j < Ps.length, i < j ∧ a ∈ mfrP (Ps.map Prod.fst) j) ∨
      (a = t ∧ ∀ j < Ps.length, t ∉ mfrP (Ps.map Prod.fst) j))
    (hstart : ∀ p ∈ Ps, G ⊆ p.1.1.D ∧
      Supports (↑p.1.1.D : Set 𝔸) (Tree.ret p.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (p.1.1.x, p.1.1.p) ∈ J p.1.1.D) :
    MFFr M sem E own G F Jr J c τ sd t ot u' Ps rs :=
  proof_mfr_fr' hsd hA hlater hstart

theorem mfr_later_same {len i : ℕ} {P P' : ℕ → Finset 𝔸} {R R' : Finset 𝔸}
    (hsame : ∀ j < len, i < j → P' j = P j) (htP : (∀ j < len, t ∉ P j) ↔ (∀ j < len, t ∉ P' j))
    (hRR : ∀ a, a ∈ R' ↔ a ∈ R)
    (hR : ∀ a, a ∈ R ↔ (∃ j < len, i < j ∧ a ∈ P j) ∨ (a = t ∧ ∀ j < len, t ∉ P j)) :
    ∀ a, a ∈ R' ↔ (∃ j < len, i < j ∧ a ∈ P' j) ∨ (a = t ∧ ∀ j < len, t ∉ P' j) :=
  proof_mfr_later_same hsame htP hRR hR

theorem mfr_thr_asm (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls₁ : List (RdL M sem E G F c τ Jr)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {q q' : (Env.goOn M sem E F (Tree.go c)).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc : Bool} {s : 𝔸} {n : ℕ}
    {NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q))
    (hkd : StMvK M sem F c t (.thr s n) q B N lb acc q')
    (hstep : (sys M sem (Env.liberal M sem E F)).step u u')
    (hA : MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
      (Ls₁.map Prod.fst) NL)
    (hn : n < Ls₁.length) (hsn : s ∈ Ls₁[n].1.2.2.1.pool.dom)
    (hpeq : ∀ j, j ≠ n → mfrP NL j = mfrP (Ls₁.map Prod.fst) j)
    (htn : t ∈ mfrP (Ls₁.map Prod.fst) n ↔ t ∈ mfrP NL n)
    (hper : ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
      MfrThr sem M E F s Ls₁[i].1 NL[i]) :
    ∃ (kd : S4K 𝔸) (u'' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))),
      StMvK M sem F c t kd q B N lb acc q' ∧ MFElR M sem E G F c τ Jr kd u u'' Ls₁ Ps ∧
      MFFr M sem E own G F Jr J c τ sd t ot u'' Ps (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
  proof_mfr_thr_asm H hfr hkd hstep hA hn hsn hpeq htn hper

theorem mfr_env_asm (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls₁ : List (RdL M sem E G F c τ Jr)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {q q' : (Env.goOn M sem E F (Tree.go c)).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc acc' : Bool}
    {NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q))
    (hkd : StMvK M sem F c t .env q B N lb acc q')
    (hmv : (sys M sem (Env.liberal M sem E F)).move u acc' u')
    (hA : MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
      (Ls₁.map Prod.fst) NL)
    (hpeq : ∀ j, mfrP NL j = mfrP (Ls₁.map Prod.fst) j)
    (hper : ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
      MfrEnv sem M E F Ls₁[i].1 NL[i]) :
    ∃ (kd : S4K 𝔸) (u'' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))),
      StMvK M sem F c t kd q B N lb acc q' ∧ MFElR M sem E G F c τ Jr kd u u'' Ls₁ Ps ∧
      MFFr M sem E own G F Jr J c τ sd t ot u'' Ps (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
  proof_mfr_env_asm H hfr hkd hmv hA hpeq hper

theorem mfr_rdEnv_now
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls₁ : List (RdL M sem E G F c τ Jr)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {q q' : (Env.goOn M sem E F (Tree.go c)).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc : Bool} {l₀ : MvLbl 𝔸 W Fml Y}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q))
    (hF : FitsAt sem σr q.2.1 z) (hMv : Move sem σr q.2.1 lb σr' q'.2.1)
    (hfit : Fits sem σr' q'.2.1) (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (ho : q'.1.out = FMap.empty) (hl : LRel NoRes lb l₀)
    (hbe : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') (hσo : σr.out = FMap.empty) :
    ∃ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))) (acc' : Bool),
      (sys M sem (Env.liberal M sem E F)).move u acc' u' ∧
      MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
        (Ls₁.map Prod.fst) NL ∧
      (∀ j, mfrP NL j = mfrP (Ls₁.map Prod.fst) j) ∧
      ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
        MfrEnv sem M E F Ls₁[i].1 NL[i] :=
  proof_mfr_rdEnv_now hfr hF hMv hfit hd ho hl hbe hσo

theorem mfRealOk_of (hT : MfrRdThrOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hE : MfrRdEnvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MFRealOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfRealOk_of hT hE

theorem mfrRdEnvOk (hL : MfrRdEnvLagOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MfrRdEnvOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfrRdEnvOk hL

theorem mfRealOk (hT : MfrRdThrOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hL : MfrRdEnvLagOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MFRealOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfRealOk hT hL

end

end SSA.V7f394f5c.SC.Pool
