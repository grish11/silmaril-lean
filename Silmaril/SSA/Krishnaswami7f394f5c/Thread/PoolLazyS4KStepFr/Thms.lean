module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopyEnv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinks.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSafe.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KStepFr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd RoundAt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

theorem sf_lift {α β γ : Type*} {R : α → β → Prop} {P : α → β → γ → Prop} :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' →
      (∀ a ∈ L, ∀ b ∈ L', R a b → ∃ g, P a b g) →
      ∃ L'' : List (β × γ), L''.map Prod.fst = L' ∧
        List.Forall₂ (fun a bg => P a bg.1 bg.2) L L'' :=
  proof_sf_lift

theorem sf_split {α β : Type*} {R : α → β → Prop} :
    ∀ (A : List β) {b : β} {C : List β} {L : List α} {L' : List β},
      List.Forall₂ R L L' → L' = A ++ b :: C →
      ∃ (A₀ : List α) (a : α) (C₀ : List α), L = A₀ ++ a :: C₀ ∧ R a b ∧ List.Forall₂ R C₀ C :=
  proof_sf_split

theorem sf_ex_iff {α β : Type*} {R : α → β → Prop} {f : α → Prop} {f' : β → Prop}
    {L : List α} {L' : List β} (h : List.Forall₂ R L L') (hf : ∀ a b, R a b → (f' b ↔ f a)) :
    (∃ b ∈ L', f' b) ↔ ∃ a ∈ L, f a :=
  proof_sf_ex_iff h hf

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem sf_fmap_empty {β : Type u} {m : FMap 𝔸 β} (h : ∀ a, m.val a = none) : m = FMap.empty :=
  proof_sf_fmap_empty h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem sf_opq_step {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hO : OpaqueRd M sem F c v r) (hF : FitsAt sem v.2.1 v.2.2.2.1 z)
    (hst : Step M sem v.2.1 v.2.2.2.1 s B N v'.2.1) (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1))
    (h1 : v'.1 = v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1) (h2 : v'.2.2 = v.2.2) :
    (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c))).step r
      (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, v'.2.1, r.2.2) ∧
    FitsAt sem r.2.1 r.2.2.2.1 z ∧ Step M sem r.2.1 r.2.2.2.1 s B N v'.2.1 ∧
    Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
    OpaqueRd M sem F c v' (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, v'.2.1, r.2.2) :=
  proof_sf_opq_step hO hF hst hd h1 h2

theorem sfOpqEarlyOk (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) :
    SFOpqEarlyOk sem M E F c :=
  proof_sfOpqEarlyOk F c

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {t : 𝔸} {ot : Option Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
  {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}

theorem sf_round_st (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l)
    {p : RdL M sem E G F c τ Jr} (hp : p ∈ Ls)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    (hR' : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u' e'.2)
    (he1 : e'.1 = p.1.1) {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hF : FitsAt sem p.1.2.2.1 p.1.2.2.2.2.1 z)
    (hst : Step M sem p.1.2.2.1 p.1.2.2.2.2.1 s B N e'.2.2.1)
    (hd : Disjoint B (p.1.2.1 ∪ supp (𝔸 := 𝔸) z.1))
    (h1 : e'.2.1 = p.1.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1) (h2 : e'.2.2.2 = p.1.2.2.2) :
    ∃ O' : OLRd M sem E G F c τ Jr, OLSt own s p.2 O' ∧ OLOk M sem own G F c τ Jr t e' O' ∧
      O'.r.2.2 = p.2.r.2.2 :=
  proof_sf_round_st H hI hp hR' he1 hF hst hd h1 h2

theorem sf_round_mv (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hopq : SFOpqEarlyOk sem M E F c)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l)
    {p : RdL M sem E G F c τ Jr} (hp : p ∈ Ls)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    (hR' : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u' e'.2)
    (he1 : e'.1 = p.1.1) {s : 𝔸} (hE : SFEarly sem M E F s p.1.2 e'.2)
    (hs : s ∉ p.2.r.2.2.1.pool.dom) :
    ∃ O' : OLRd M sem E G F c τ Jr, OLMvE own p.2 O' ∧ OLOk M sem own G F c τ Jr t e' O' ∧
      O'.r.2.2.1 = p.2.r.2.2.1 :=
  proof_sf_round_mv H hlink hopq hI hp hR' he1 hE hs

theorem s4StepFrOk_of (hreal : SFRealOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hopq : SFOpqEarlyOk sem M E F c) (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4StepFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4StepFrOk_of hreal hopq hlink

end

end SSA.V7f394f5c.SC.Pool
