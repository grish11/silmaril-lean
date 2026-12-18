module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KBegin.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopyEnv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinks.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSafe.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem mf_link_mv (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    (hok : OLOk M sem own G F c τ Jr t e O)
    (hne : NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x)
    (hpriv : ∀ a ∈ O.r.2.2.1.pool.dom, a ≠ t → O.θ a ∈ O.x.priv)
    (hns : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₀ : Part 𝔸 W Fml), O.r.2.2.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀))
    (hm : MFMvRd M sem E F c Jr K e e' O.r r') :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLMv own K O O' ∧
      OLOk M sem own G F c τ Jr t e' O' :=
  proof_mf_link_mv hlink H hok hne hpriv hns hm

theorem mf_link_E (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hok : OLOk M sem own G F c τ Jr t e O)
    (hne : NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x)
    (hpriv : ∀ a ∈ O.r.2.2.1.pool.dom, a ≠ t → O.θ a ∈ O.x.priv)
    (hns : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₀ : Part 𝔸 W Fml), O.r.2.2.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀))
    (hm : MFMvRd M sem E F c Jr (MFKE M sem E F c) e e' O.r r') :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLMvE own O O' ∧
      OLOk M sem own G F c τ Jr t e' O' :=
  proof_mf_link_E hlink H hok hne hpriv hns hm

theorem mf_link_st (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t s : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hok : OLOk M sem own G F c τ Jr t e O)
    (hne : NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x)
    (hsafe : SafeActs M O.l.2.1) (hm : MFStRd M sem E F c s e e' O.r r') :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLSt own s O O' ∧
      OLOk M sem own G F c τ Jr t e' O' :=
  proof_mf_link_st H hok hne hsafe hm

theorem mf_begs_fr {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls₁ : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (h0 : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (h : S4Begs M sem E own G F Jr J c τ sd t ot u r Ls Ls₁) :
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ r :=
  proof_mf_begs_fr h0 h

theorem mf_ofFn_map {α γ δ : Type u} (Ps : List (α × δ)) (f : (i : ℕ) → i < Ps.length → γ)
    (g : γ → δ) (hf : ∀ i (hi : i < Ps.length), g (f i hi) = Ps[i].2) :
    (List.ofFn fun j : Fin Ps.length => (Ps[j.1].1, f j.1 j.2)).map
      (fun p => (p.1, g p.2)) = Ps :=
  proof_mf_ofFn_map Ps f g hf

theorem mf_ofFn_mem {α γ δ : Type u} (Ps : List (α × δ)) (f : (i : ℕ) → i < Ps.length → γ)
    (P : α × γ → Prop) (hf : ∀ i (hi : i < Ps.length), P (Ps[i].1, f i hi)) :
    ∀ p ∈ (List.ofFn fun j : Fin Ps.length => (Ps[j.1].1, f j.1 j.2)), P p :=
  proof_mf_ofFn_mem Ps f P hf

theorem mf_rdDk_of_at {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l) :
    MFRdDk M sem E G F c τ Jr t Ls :=
  proof_mf_rdDk_of_at hI

theorem s4MoveFrOk_of (h2 : MFRealOk sem M E own G Rs F Jr J J' sd c c' τ)
    (h3 : MFContRealOk sem M E own G Rs F Jr J J' sd c c' τ)
    (h4 : MFContLinkOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4MoveFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4MoveFrOk_of h2 h3 h4 hlink

theorem mf_contLinkOk_of (hret : MFRetLinkOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MFContLinkOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mf_contLinkOk_of hret hlink

end

end SSA.V7f394f5c.SC.Pool
