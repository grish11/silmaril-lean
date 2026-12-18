module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdBindA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdBind

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdBind
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fbd_lzBd_cons {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} {w u : 𝔸} (hw : w ∈ x.wait) (hu : u ∈ l.given)
    (hs : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (hd : Disjoint l.names x.wait)
    {y : LzSt 𝔸 S W Fml Y Q} (h : LzBd (x.bind w u) l y) : LzBd x l y :=
  proof_fbd_lzBd_cons hw hu hs hd h

theorem fbd_all {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {gh : BkGh 𝔸}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {lbl : MvLbl 𝔸 W Fml Z} (hgD : lbl.given ⊆ Dl) :
    ∀ (n : ℕ) (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
    pre.length ≤ n →
    FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x) →
    Disjoint lbl.names x.wait →
    ∃ (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (pre' : List (𝔸 × 𝔸)),
      (y = x ∨ LzBd (Z := Z) x lbl y) ∧ (∀ b ∈ pre', b ∈ pre ∧ b.2 ∉ lbl.given) ∧
      (shown y).2 = (shown x).2 ∧ y.priv = x.priv ∧ y.wait ⊆ x.wait ∧
      bdPerm pre' • y.pool = bdPerm pre • x.pool ∧ bdPerm pre' • y.park = bdPerm pre • x.park ∧
      FwdAtW M sem E own G Rs F τz d θ pre' gh y r (Dl, σl, Sum.inl y) :=
  proof_fbd_all H hgD

/-- Bind the stand-ins required by the label. -/
theorem fwdBindOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdBindOk M sem E own G Rs F τz d Jr :=
  proof_fwdBindOk E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
