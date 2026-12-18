module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetLink
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem step_lk_held {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {n : 𝔸} {R R' : Fml}
    (h0 : σ.lk.val n = some (R, .held)) (h1 : σ'.lk.val n = some (R', .held)) :
    σ'.lk.val n = σ.lk.val n :=
  proof_step_lk_held h h0 h1

theorem step_th_run {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {n : 𝔸} {Q Q' : Fml}
    (h0 : σ.th.val n = some (Q, .running)) (h1 : σ'.th.val n = some (Q', .running)) :
    σ'.th.val n = σ.th.val n :=
  proof_step_th_run h h0 h1

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem fwdW_tbl_keep (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    (hT : (θ' • r'.2.1).toTbl = (θ • r.2.1).toTbl)
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (hst : Step M sem l.2.1 g s B N l'.2.1) :
    l'.2.1.toTbl = l.2.1.toTbl :=
  proof_fwdW_tbl_keep hat hat' hT hst

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem estep_step {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part v v') :
    ∃ (g : Part 𝔸 W Fml) (s : 𝔸) (B N : Finset 𝔸), Step M sem v.2.1 g s B N v'.2.1 :=
  proof_estep_step h

theorem copyKept_of_tbl {Q : Type u} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr} (hT : σr'.toTbl = σr.toTbl) :
    CopyKept θ pre x σr σr' :=
  proof_copyKept_of_tbl hT

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem olSt_tbl_keep {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O')
    (hT : O'.r.2.1.toTbl = O.r.2.1.toTbl) : O'.l.2.1.toTbl = O.l.2.1.toTbl :=
  proof_olSt_tbl_keep hs hT

theorem frLinkStOk_of_copy (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t s : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hok : OLOk M sem own G F c τ Jr t e O) (he1 : e'.1 = e.1)
    (hstep : (sys M sem
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c))).step O.r r')
    (hdat : ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
      FitsAt sem O.r.2.1 O.r.2.2.2.1 z ∧ Step M sem O.r.2.1 O.r.2.2.2.1 s B N r'.2.1 ∧
      Disjoint B (O.r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ r'.1 = O.r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
      r'.2.2 = O.r.2.2)
    (hopq : OpaqueRd M sem F c e'.2 r') (hcopy : CopyKept O.θ O.pre O.x O.r.2.1 r'.2.1)
    (hsafe : SafeActs M O.l.2.1) (hout : O.r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLSt own s O O' ∧
      OLOk M sem own G F c τ Jr t e' O' :=
  proof_frLinkStOk_of_copy H hok he1 hstep hdat hopq hcopy hsafe hout

theorem frLinkStOk_via_copy : FrLinkStOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_frLinkStOk_via_copy

theorem frRetLinkOk : FrRetLinkOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_frRetLinkOk

theorem mfRetLinkOk : MFRetLinkOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfRetLinkOk

end

end SSA.V7f394f5c.SC.Pool
