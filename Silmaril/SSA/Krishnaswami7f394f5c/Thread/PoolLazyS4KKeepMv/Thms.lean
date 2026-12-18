module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGivenR.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepMv.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepMv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KKeepMv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V79f482db.SC.Pool (StepDark)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}

theorem kmv_rtg_left {α : Type u} {r p : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen (fun x y => r x y ∧ p x y) a b) : Relation.ReflTransGen r a b :=
  proof_kmv_rtg_left h

theorem kmv_one_lk {acc : Bool} {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (hm : (sdSys M sem (Env.lazyOf M sem E G Rs F)).move v acc w)
    (hz : LzStepTo M sem E G Rs F T V sn v.1 w.1) (hin : m ∈ v.2.1)
    (he : v.1.2.1.lk.val m = T.lk.val m) : m ∈ w.2.1 ∧ w.1.2.1.lk.val m = T.lk.val m :=
  proof_kmv_one_lk hm hz hin he

theorem kmv_one_th {acc : Bool} {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (hm : (sdSys M sem (Env.lazyOf M sem E G Rs F)).move v acc w)
    (hz : LzStepTo M sem E G Rs F T V sn v.1 w.1) (hin : m ∈ v.2.2)
    (he : v.1.2.1.th.val m = T.th.val m) : m ∈ w.2.2 ∧ w.1.2.1.th.val m = T.th.val m :=
  proof_kmv_one_th hm hz hin he

theorem kmv_chain_lk {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen
      (fun a b => (sdSys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
        LzStepTo M sem E G Rs F T V sn a.1 b.1) v w)
    (hin : m ∈ v.2.1) (he : v.1.2.1.lk.val m = T.lk.val m) :
    m ∈ w.2.1 ∧ w.1.2.1.lk.val m = T.lk.val m :=
  proof_kmv_chain_lk h hin he

theorem kmv_chain_th {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen
      (fun a b => (sdSys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
        LzStepTo M sem E G Rs F T V sn a.1 b.1) v w)
    (hin : m ∈ v.2.2) (he : v.1.2.1.th.val m = T.th.val m) :
    m ∈ w.2.2 ∧ w.1.2.1.th.val m = T.th.val m :=
  proof_kmv_chain_th h hin he

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem olKeepMvOk : OLKeepMvOk sem M E own G F Jr c τ :=
  proof_olKeepMvOk

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

variable {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}

theorem olNotGivenMvOk : OLNotGivenMvOk sem M E own G F Jr c c' τ :=
  proof_olNotGivenMvOk

theorem stepDark_of_tbl {Q : Type u} {X : Type u} [Nominal 𝔸 X] (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸}
    (h : v'.1.2.1.toTbl = v.1.2.1.toTbl) : StepDark n v v' :=
  proof_stepDark_of_tbl n h

theorem olNotGivenSt_of_dark {s t : 𝔸} {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLSt own s O O') (he1 : e'.1 = e.1) {n : 𝔸}
    (hd : StepDark n (O.l, O.PL, O.PT) (O'.l, O'.PL, O'.PT))
    (hN : NotGiven M sem G F c c' τ Jr t e O n) : NotGiven M sem G F c c' τ Jr t e' O' n :=
  proof_olNotGivenSt_of_dark h he1 hd hN

end

end SSA.V7f394f5c.SC.Pool
