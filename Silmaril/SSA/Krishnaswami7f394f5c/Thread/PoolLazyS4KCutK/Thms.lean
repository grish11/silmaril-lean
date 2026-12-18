module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryK.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCutK.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCutK

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCutK
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt RdL)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)

section

variable {L : Type*} [SepAlg L]

theorem ck_grow {a b U a' U' δ : L} (h1 : Join a b U) (h2 : Join a' b U') (hU : Join δ U U') :
    Join δ a a' :=
  proof_ck_grow h1 h2 hU

theorem ck_grow_right {σ ρ ρ' a a' δ : L} (h1 : Join σ ρ a) (h2 : Join σ ρ' a')
    (hd : Join δ a a') : Join δ ρ ρ' :=
  proof_ck_grow_right h1 h2 hd

theorem ck_pair {a b a' b' δ : L} (h : Sub a b) (ha : a' = a ∨ (Join δ a a' ∧ Join δ b b'))
    (hb : b' = b ∨ Join δ b b') : Sub a' b' :=
  proof_ck_pair h ha hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem ck_tokIn_step {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hk : σ.tok.dom ⊆ σ.pool.dom ∪ σ.out.dom) :
    σ'.tok.dom ⊆ σ'.pool.dom ∪ σ'.out.dom :=
  proof_ck_tokIn_step h hk

theorem ck_tokIn_move {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hk : σ.tok.dom ⊆ σ.pool.dom ∪ σ.out.dom) :
    σ'.tok.dom ⊆ σ'.pool.dom ∪ σ'.out.dom :=
  proof_ck_tokIn_move h hk

theorem ck_move_rest {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : σ'.rest = σ.rest :=
  proof_ck_move_rest h

theorem ck_step_rest {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') : ∃ δ, Join δ σ.rest σ'.rest :=
  proof_ck_step_rest h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem ck_cut {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) :
    ∃ a, Join p.2.r.2.1.rest p.2.r.2.2.1.rest a ∧ Join a (ckB p.2).rest u.2.1.rest :=
  proof_ck_cut hFr hp

theorem ck_mvR {O O' : OLRd M sem E G F c τ Jr} (h : OLMvR own O O') :
    O'.r.2.1.rest = O.r.2.1.rest ∧ O'.r.2.2.2.2 = O.r.2.2.2.2 :=
  proof_ck_mvR h

theorem ck_mvE {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O') :
    O'.r.2.1.rest = O.r.2.1.rest ∧ O'.r.2.2.1.rest = O.r.2.2.1.rest :=
  proof_ck_mvE h

theorem ck_ct {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLCt own t O O') :
    O'.r.2.2.2.2 = O.r.2.2.2.2 :=
  proof_ck_ct h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem ck_restCut_iff {Ls : List (RdL M sem E G F c τ Jr)} :
    S4RestCut M sem E G F Jr c τ Ls ↔ Ls.Pairwise ckRC :=
  proof_ck_restCut_iff

theorem ck_estep {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part v v') :
    ∃ (g : Part 𝔸 W Fml) (s : 𝔸) (B N : Finset 𝔸), Step M sem v.2.1 g s B N v'.2.1 :=
  proof_ck_estep h

theorem ck_emove {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv v v') :
    ∃ (g g' : Part 𝔸 W Fml) (l : MvLbl 𝔸 W Fml X), Move sem v.2.1 g l v'.2.1 g' :=
  proof_ck_emove h

theorem ck_rc_start {t : 𝔸} (pj pi : RdL M sem E G F c τ Jr) (hS : OLStartAt t pi.1.1 pi.2) :
    ckRC pj pi :=
  proof_ck_rc_start pj pi hS

theorem ck_ct_rc {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hFr' : S4Fr M sem E own G F Jr J c τ sd t ot u Ls' r') {p p' : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) (hp' : p' ∈ Ls') (hct : OLCt own t p.2 p'.2) (pj : RdL M sem E G F c τ Jr)
    (h : ckRC pj p) : ckRC pj p' :=
  proof_ck_ct_rc hFr hFr' hp hp' hct pj h

theorem s4CutOk : S4CutOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4CutOk

end

end SSA.V7f394f5c.SC.Pool
