module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPriv.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPriv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KPriv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt RStart)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre pre' : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem pv_theta_rest (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hag : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {a : 𝔸} (ha : a ∈ r.2.2.1.pool.dom) :
    θ' a = θ a :=
  proof_pv_theta_rest hat hag ha

theorem pv_mvrec {start : Prop} {D Dl : Finset 𝔸} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool} {ek : Prop} {t : 𝔸}
    (h : MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek)
    (hth : ∀ a ∈ q.1.pool.dom, θ' a = θ a)
    (hpv : ∀ a ∈ q.1.pool.dom, a ≠ t → θ a ∈ x.priv)
    (hct : ∀ (a : 𝔸) (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o → a = t) :
    ∀ a ∈ q'.1.pool.dom, a ≠ t → θ' a ∈ x'.priv :=
  proof_pv_mvrec h hth hpv hct

theorem pv_step_env {L : SSA.Pool.Env 𝔸 W Fml Zr} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × L.Q}
    (h : (sys M sem L).step a b) : b.2.2 = a.2.2 :=
  proof_pv_step_env h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem pv_olst {s t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLSt own s O O')
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_olst h hpv

theorem pv_olmv {t : 𝔸}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O')
    (hK : ∀ σr σr' q B N lb acc q', K σr σr' q B N lb acc q' →
      ∀ (a : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o → a = t)
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_olmv h hK hpv

theorem pv_olmvR {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLMvR own O O')
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_olmvR h hpv

theorem pv_olmvE {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O')
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_olmvE h hpv

theorem pv_ct {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : PvCt own t O O')
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_ct h hpv

theorem pv_start {t : 𝔸} {s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} (h : OLStartAt t s O) : PvPriv t O :=
  proof_pv_start h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem pv_stage_move {t : 𝔸} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc : Bool}
    {start ek : Prop}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hag : ∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a)
    (hrec : MvRec M sem E F (Tree.go c) θ pre x θ' pre' x' start D l.1 q q' B N lb acc ek)
    (hpv : ∀ a ∈ q.1.pool.dom, a ≠ t → θ a ∈ x.priv)
    (hct : ∀ (a : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
      lb = .cont a z p o → a = t) :
    ∀ a ∈ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q').2.2.1.pool.dom, a ≠ t → θ' a ∈ x'.priv :=
  proof_pv_stage_move hat hag hrec hpv hct

theorem pv_getLast {α : Type u} (L₀ : List α) (p : α) : (L₀ ++ [p]).getLast? = some p :=
  proof_pv_getLast L₀ p

theorem pv_at_last {α : Type u} (L₀ L₁ : List α) (p p' : α) :
    (L₀ ++ p' :: L₁)[(L₀ ++ [p]).length - 1]? = some p' :=
  proof_pv_at_last L₀ L₁ p p'

theorem s4DkPrivOk (hC : PvContAt M sem E own G Rs F Jr J J' sd c c' τ) :
    S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkPrivOk hC

theorem pvContAt : PvContAt M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_pvContAt

theorem s4DkPriv : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkPriv

end

end SSA.V7f394f5c.SC.Pool
