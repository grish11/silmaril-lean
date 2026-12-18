module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepMv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt OwnSided RdL S4I5 S4K)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X]

theorem i3_lib_free {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q] {F : L.Q → Prop}
    {x x' : LibSt 𝔸 S W Fml X L.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : (SSA.SC.Pool.Env.liberal M sem L F).move x B N l acc x') : x'.free ⊆ x.free :=
  proof_i3_lib_free h

theorem i3_goOn_free {Zr : Type u} {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q]
    {F : L.Q → Prop} {d : Zr → Tree (thrSigF 𝔸 Fml S).R X} {q q' : (Env.goOn M sem L F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : (Env.goOn M sem L F d).move q B N lb acc q') : q'.2.2.free ⊆ q.2.2.free :=
  proof_i3_goOn_free h

theorem i3_mem_free {Q : Type u} [MulAction (FinPerm 𝔸) Q] {L L' : LibSt 𝔸 S W Fml X Q}
    {θ θ' : FinPerm 𝔸} {n : 𝔸} (hsub : L'.free ⊆ L.free) (hn : θ' n ∈ (θ' • L').free) :
    θ n ∈ (θ • L).free :=
  proof_i3_mem_free hsub hn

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

theorem i3_free {t : 𝔸} {kd : S4K 𝔸} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hf : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (hf' : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre' gh' x' r' l')
    (hst : StTrK M sem E G Rs F c t kd θ pre x r l θ' pre' x' r' l') (n : 𝔸)
    (hn : θ' n ∈ x'.env.free) : θ n ∈ x.env.free :=
  proof_i3_free hf hf' hst n hn

theorem i3_fix {t : 𝔸} {e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} {n : 𝔸} (hO : OLOk M sem own G F c τ Jr t e O)
    (hN : NotGiven M sem G F c c' τ Jr t e O (O.θ n)) : O.θ n = n :=
  proof_i3_fix hO hN

theorem i3_carry {t : 𝔸} {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O O' : OLRd M sem E G F c τ Jr} {n : 𝔸} (hO : OLOk M sem own G F c τ Jr t e O)
    (hO' : OLOk M sem own G F c τ Jr t e' O')
    (hN : NotGiven M sem G F c c' τ Jr t e O (O.θ n))
    (hK : NotGiven M sem G F c c' τ Jr t e O n → NotGiven M sem G F c c' τ Jr t e' O' n) :
    NotGiven M sem G F c c' τ Jr t e' O' (O'.θ n) :=
  proof_i3_carry hO hO' hN hK

theorem i3_side_lk {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σr : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {Ls : List (RdL M sem E G F c τ Jr)}
    (h5 : S4I5 M sem E G F Jr c τ θ pre x x.env.free σr Ls)
    (h6 : OwnSided M sem E G F Jr c τ θ pre x Ls.tail) {ℓ k : 𝔸}
    {en : Fml × LockE (Part 𝔸 W Fml)} (he : σr.lk.val ℓ = some en)
    (hk : k ∈ supp (𝔸 := 𝔸) en.2.part) (hf : θ k ∈ x.env.free) :
    ∃ p ∈ Ls, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) ℓ :=
  proof_i3_side_lk h5 h6 he hk hf

theorem i3_side_th {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σr : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {Ls : List (RdL M sem E G F c τ Jr)}
    (h5 : S4I5 M sem E G F Jr c τ θ pre x x.env.free σr Ls)
    (h6 : OwnSided M sem E G F Jr c τ θ pre x Ls.tail) {a k : 𝔸}
    {en : Fml × ThrE (Part 𝔸 W Fml)} (he : σr.th.val a = some en)
    (hk : k ∈ supp (𝔸 := 𝔸) en.2.part) (hf : θ k ∈ x.env.free) :
    ∃ p ∈ Ls, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a :=
  proof_i3_side_th h5 h6 he hk hf

theorem i3_last (hB : I3BeginOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' L₀ : List (RdL M sem E G F c τ Jr)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {p p' : RdL M sem E G F c τ Jr} {n : 𝔸} (hsd : n ∉ sd)
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hFr' : S4Fr M sem E own G F Jr J c τ sd t ot u Ls' r')
    (hI3 : ∀ pi ∈ Ls, NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n))
    (hLs : Ls = L₀ ++ [p]) (hp1 : p'.1.1 = p.1.1) (hct : OLCt own t p.2 p'.2)
    (hLs' : Ls' = L₀ ++ [p'] ∨ ∃ pn : RdL M sem E G F c τ Jr, Ls' = L₀ ++ [p', pn] ∧
      OLStartAt t pn.1.1 pn.2 ∧ OLRd.Fwd own pn.2 ∧
      ∃ (x' : A) (rp : Part 𝔸 W Fml), p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), rp) ∧
        pn.1.1.x = x' ∧ pn.1.1.p = rp ∧ pn.1.1.D = u.1 ∧ pn.1.1.o = p.1.2.2.1.tok.val t) :
    ∀ pi ∈ Ls', NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n) :=
  proof_i3_last hB H hsd hFr hFr' hI3 hLs hp1 hct hLs'

theorem s4DkI3Ok_of (hD : I3StDarkOk M sem E own G F c τ Jr)
    (hS : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ)
    (hB : I3BeginOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI3Ok_of hD hS hB

end

end SSA.V7f394f5c.SC.Pool
