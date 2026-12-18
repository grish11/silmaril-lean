module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Begin.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Begin.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Begin

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2Begin
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt PreLink RdL S4K)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem i2b_move_out {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml X} (h : Move sem σ g lz σ' g') {k : 𝔸} {y : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} (ho : σ.out.val k = some (y, p))
    (ht : σ.tok.val k = o) :
    lz = .cont k y p o ∨ (σ'.out.val k = some (y, p) ∧ σ'.tok.val k = o) :=
  proof_i2b_move_out h ho ht

theorem i2b_chain {X α : Type u} [Nominal 𝔸 X] (f : α → Cfg 𝔸 S W Fml X) (sn : Finset 𝔸)
    {R : α → α → Prop}
    (hR : ∀ a b, R a b → ∃ (lz : MvLbl 𝔸 W Fml X) (g g' : Part 𝔸 W Fml),
      Move sem (f a) g lz (f b) g' ∧ lz.names ⊆ sn)
    {a b : α} (hab : Relation.ReflTransGen R a b) {k : 𝔸} {y : X} {p : Part 𝔸 W Fml}
    {o : Option Fml} (ho : (f a).out.val k = some (y, p)) (ht : (f a).tok.val k = o)
    (hb : (f b).out.val k = none) :
    (MvLbl.cont k y p o : MvLbl 𝔸 W Fml X).names ⊆ sn :=
  proof_i2b_chain f sn hR hab ho ht hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs₀ : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F₀ : E₀.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem i2b_pre_nil_of_out {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q}
    (h : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (ho : r.2.1.out ≠ FMap.empty) : ∀ b ∈ pre, False :=
  proof_i2b_pre_nil_of_out h ho

theorem i2b_out_of_pre {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q}
    (h : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    {b : 𝔸 × 𝔸} (hb : b ∈ pre) : r.2.1.out = FMap.empty :=
  proof_i2b_out_of_pre h hb

theorem i2b_new_given
    (hT : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z : Y ⊕ A,
      Sum.map id τ (π • z) = π • Sum.map id τ z)
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q}
    (hf : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (hf' : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ' pre' gh' x' r' l')
    {st : Prop} {D : Finset 𝔸} (hlink : PreLink θ pre pre' st D l.1)
    (hag : ∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a)
    (hch : Relation.ReflTransGen
      (fun a b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q =>
        ∃ (lz : MvLbl 𝔸 W Fml (Y ⊕ A')) (g g' : Part 𝔸 W Fml),
          Move sem a.2.1 g lz b.2.1 g' ∧ lz.names ⊆ x'.seen) l l')
    {t : 𝔸} {y : Y ⊕ A} {rp : Part 𝔸 W Fml} {o : Option Fml}
    (hout : r.2.1.out.val t = some (y, rp)) (htok : r.2.1.tok.val t = o) :
    ∀ b ∈ pre',
      θ'⁻¹ b.2 ∉ (MvLbl.cont t (Sum.map id τ y) rp o : MvLbl 𝔸 W Fml (Y ⊕ A')).given :=
  proof_i2b_new_given hT hf hf' hlink hag hch hout htok

end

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

theorem i2b_ties {kd : S4K 𝔸} {t : 𝔸}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' L₀ : List (RdL M sem E G F c τ Jr)} {p p' pn : RdL M sem E G F c τ Jr}
    (hel : S4El own t kd u u' Ls Ls') (hLs : Ls = L₀ ++ [p]) (hLs' : Ls' = L₀ ++ [p', pn]) :
    u' = u ∧ (kd = .cont → L₀ = []) ∧ ∃ (x₀ : A) (rp : Part 𝔸 W Fml),
      p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x₀), rp) ∧ pn.1.1.x = x₀ ∧
      pn.1.1.p = rp ∧ pn.1.1.D = u.1 ∧ pn.1.1.o = p.1.2.2.1.tok.val t :=
  proof_i2b_ties hel hLs hLs'

theorem i2b_stage_out {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) (hLs : Ls = [p]) {x₀ : A}
    {rp : Part 𝔸 W Fml} (hret : p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x₀), rp))
    {zz : Y ⊕ A} {pp : Part 𝔸 W Fml} (hout : r.2.1.out.val t = some (zz, pp)) :
    zz = Sum.inr x₀ ∧ pp = rp ∧ r.2.1.tok.val t = p.1.2.2.1.tok.val t :=
  proof_i2b_stage_out hFr hLs hret hout

theorem i2b_start (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {pn : RdL M sem E G F c τ Jr}
    {x₀ : A} {rp : Part 𝔸 W Fml} {tk : Option Fml} (hst : OLStartAt t pn.1.1 pn.2)
    (hx : pn.1.1.x = x₀) (hpx : pn.1.1.p = rp) (hD : pn.1.1.D = u.1) (ho : pn.1.1.o = tk)
    {n : 𝔸} (hsd : n ∉ sd)
    (hng : n ∉ (MvLbl.cont t (Sum.inr (τ x₀) : Y ⊕ A') rp tk : MvLbl 𝔸 W Fml (Y ⊕ A')).given)
    (hnu : n ∈ u.1) : NotGiven M sem G F c c' τ Jr t pn.1 pn.2 n :=
  proof_i2b_start H hst hx hpx hD ho hsd hng hnu

theorem i2BeginOk (hK : I2StageKnOk M sem E own G Rs F Jr J J' sd c c' τ) :
    I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_i2BeginOk hK

end

end SSA.V7f394f5c.SC.Pool
