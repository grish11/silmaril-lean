module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI4
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OwnSided RdL S4I2 S4I2k S4I3 S4I6)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain roundF slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem RawChain.snoc {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ g₂ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : RawChain sem σ g σ₁ g₁) (hl : IsTake l)
    (hm : Move sem σ₁ g₁ l σ₂ g₂) : RawChain sem σ g σ₂ g₂ :=
  RawChain.proof_snoc h hl hm

theorem RGet.reach {σ : Cfg 𝔸 S W Fml X} {g q : Part 𝔸 W Fml} {m m' : 𝔸}
    (h : RGet sem σ g m q) (hm : m' ∈ q.2.2.1.dom) : RReach sem σ g m' :=
  RGet.proof_reach h hm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}

theorem fwdW_backInv_of_lk (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (hl : x.pool.lk.val ℓ = some e) :
    BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env) :=
  proof_fwdW_backInv_of_lk hat hl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem bdPerm_stand : ∀ {L : List (𝔸 × 𝔸)} {A : Finset 𝔸}, (∀ b ∈ L, b.1 ∈ A) →
    (∀ b ∈ L, b.2 ∉ A) → (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
    ∀ {w u : 𝔸}, (w, u) ∈ L → bdPerm L w = u :=
  proof_bdPerm_stand

theorem fwdW_bdPerm_stand (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hI : BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env))
    {w u : 𝔸} (hb : (w, u) ∈ pre) : bdPerm pre w = u :=
  proof_fwdW_bdPerm_stand hat hI hb

theorem mem_supp_smul_of {X : Type u} [Nominal 𝔸 X] {y : X} {a : 𝔸} (π : FinPerm 𝔸)
    (h : a ∈ supp (𝔸 := 𝔸) y) : π a ∈ supp (𝔸 := 𝔸) (π • y) :=
  proof_mem_supp_smul_of π h

theorem noExp_of_name (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hat : FwdAt M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hname : ∀ g₀ : Part 𝔸 W Fml,
      BigJoin (l.2.1.part ((Env.liberal M sem E₀ F).part x.env))
        (l.2.1.slots.filter fun i => slotOwn i) g₀ →
      ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x.priv → ¬ Disjoint (Lbl.release ℓ p : SSA.Pool.Lbl 𝔸 W Fml).names (x.wait ∪ x.env.free) →
      RGet sem r.2.1 (θ⁻¹ • g₀) (θ⁻¹ (bdPerm pre ℓ)) (θ⁻¹ • bdPerm pre • p) → False) :
    NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x :=
  proof_noExp_of_name hP1 hP2 hat hname

end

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

theorem dark_mem_part {ℓ a : 𝔸} {p : Part 𝔸 W Fml}
    (ha : a ∈ (Lbl.release ℓ p : SSA.Pool.Lbl 𝔸 W Fml).names) (hne : a ≠ ℓ) : a ∈ supp (𝔸 := 𝔸) p :=
  proof_dark_mem_part ha hne

theorem noExp_round (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP3 : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hTk : S4TokIn u.2.1) (hRc : S4RestCut M sem E G F Jr c τ Ls)
    (h2 : S4I2 M sem E G F Jr c c' τ t Ls) (h6 : S4I6 M sem E G F Jr c τ Ls)
    {L₁ L₂ : List (RdL M sem E G F c τ Jr)} {pj : RdL M sem E G F c τ Jr}
    (hL : Ls = L₁ ++ pj :: L₂)
    (ih : ∀ pi ∈ L₂, NoExp sem pi.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.x.env)
      pi.2.pre pi.2.x) :
    NoExp sem pj.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pj.2.x.env)
      pj.2.pre pj.2.x :=
  proof_noExp_round hP1 hP2 hP3 H hFr hTk hRc h2 h6 hL ih

theorem noExp_stage (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP4 : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hTk : S4TokIn u.2.1) (hRc : S4RestCut M sem E G F Jr c τ Ls)
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (h2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail)
    (h3 : S4I3 M sem E G F Jr c c' τ t θ x.env.free Ls)
    (h6k : OwnSided M sem E G F Jr c τ θ pre x Ls.tail)
    (ih : ∀ pi ∈ Ls.tail, NoExp sem pi.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.x.env)
      pi.2.pre pi.2.x) :
    NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x :=
  proof_noExp_stage hP1 hP2 hP4 H hFr hTk hRc hat h2k h3 h6k ih

theorem s4I4_state (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP3 : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (hP4 : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hTk : S4TokIn u.2.1) (hRc : S4RestCut M sem E G F Jr c τ Ls)
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (h2 : S4I2 M sem E G F Jr c c' τ t Ls)
    (h2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail)
    (h3 : S4I3 M sem E G F Jr c c' τ t θ x.env.free Ls)
    (h6 : S4I6 M sem E G F Jr c τ Ls)
    (h6k : OwnSided M sem E G F Jr c τ θ pre x Ls.tail) :
    S4I4 M sem E G F Jr c τ Ls ∧ NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x :=
  proof_s4I4_state hP1 hP2 hP3 hP4 H hFr hTk hRc hat h2 h2k h3 h6 h6k

theorem s4DkI4Ok_of (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP3 : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (hP4 : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ) :
    S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI4Ok_of hP1 hP2 hP3 hP4

end

end SSA.V7f394f5c.SC.Pool
