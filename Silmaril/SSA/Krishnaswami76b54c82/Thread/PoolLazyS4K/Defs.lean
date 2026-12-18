module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4K
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start RStart)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start SafeActs tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv GivenChainOk StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree PEHyp RoundPool sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd olStart roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

structure S4Hyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop where
  fwd : FwdHyp M sem E own G Rs F (Sum.map id τ) (Tree.go c) Jr
  pe : PEHyp M sem own
  gc : GivenChainOk (X := Y ⊕ A') M sem (fun _ => ∅) own
  s3 : ∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
      (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
      (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
      FwdStepOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr' ∧
      FwdMoveOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr'
  unif : UnifHypR M sem J J' sd c c' τ
  prem : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p
  jr : ∀ (D : Finset 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), G ⊆ D →
    (z, p) ∈ sumPost Set.univ (J D) → Jr z p

def S4FirstOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
    PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
    (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
    g = (Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F (Tree.go c)) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    StageOk M sem J sd G c c' τ D σr g o →
    S4Inv M sem E own G Rs F Jr J c c' τ sd 1 [] (LzSt.start S Y g o sn) (D, σr, ((⟨Tbl.nil, FMap.empty,
      FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) (D, σ, Sum.inl (LzSt.start S Y g o sn))

def S4StepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    CopyKept θ pre x r.2.1 r'.2.1 ∧
    ∀ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' → l'.2.2 = l.2.2 →
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre gh' x r' l' →
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ' pre x r' l'

def S4MoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) ∧
    (∀ lz : MvLbl 𝔸 W Fml (Y ⊕ A'),
        RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z) (θ • lb) lz →
      Disjoint lz.given x.env.free) ∧
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml),
        RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q' →
        lb = .node (.stop a p) → θ a ∈ x.priv) ∧
    ∀ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
      (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s →
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' →
      (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) →
      PreLink θ pre pre' (q.1.pool = FMap.empty) D l.1 →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre' gh' x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l' →
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ' pre' x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

def OLRd.Fwd (own : W → Finset 𝔸) (O : OLRd M sem E G F c τ Jr) : Prop :=
  FwdAt M sem (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
    (Sum.map id τ) (Tree.go c) O.θ O.pre O.gh O.x O.r O.l

structure OLStartAt (t : 𝔸) (s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O : OLRd M sem E G F c τ Jr) : Prop where
  θ : O.θ = 1
  pre : O.pre = []
  lz : (O.l, O.PL, O.PT) = olStart M sem G F c τ Jr t s O.sn
  real : O.r = (s.D, Cfg.one s.T t (c s.x) s.p s.o,
    ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), s.rest.2.1,
      LibSt.start S Y s.rest.2.1 (s.rest : (Env.roundEnv M sem E F).Q)))
  x : O.x = LzSt.start S Y s.rest.2.1
    (LibSt.start S Y s.rest.2.1 (s.rest : (Env.roundEnv M sem E F).Q)) O.sn

structure OLSt (own : W → Finset 𝔸) (s : 𝔸) (O O' : OLRd M sem E G F c τ Jr) : Prop where
  fwd : OLRd.Fwd own O
  fwd' : OLRd.Fwd own O'
  real : ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
    FitsAt sem O.r.2.1 O.r.2.2.2.1 z ∧ Step M sem O.r.2.1 O.r.2.2.2.1 s B N O'.r.2.1 ∧
    Disjoint B (O.r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ O'.r.1 = O.r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
    O'.r.2.2 = O.r.2.2
  copy : CopyKept O.θ O.pre O.x O.r.2.1 O'.r.2.1
  lz : (sdSys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
    (roundF M sem E F))).step (O.l, O.PL, O.PT) (O'.l, O'.PL, O'.PT)
  env : O'.l.2.2 = O.l.2.2
  pre : O'.pre = O.pre
  x : O'.x = O.x
  sn : O'.sn = O.sn
  θ : ∀ a ∈ O.r.1, O.θ a ∈ O.l.1 → O'.θ a = O.θ a

structure OLMv (own : W → Finset 𝔸)
    (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) → (Env.goOn M sem (Env.roundEnv M sem E F)
      (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool → (Env.goOn M sem (Env.roundEnv M sem E F)
        (roundF M sem E F) (Tree.go c)).Q → Prop)
    (O O' : OLRd M sem E G F c τ Jr) : Prop where
  fwd : OLRd.Fwd own O
  fwd' : OLRd.Fwd own O'
  mv : ∃ (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)) (q q' : (Env.goOn M sem (Env.roundEnv M sem E F)
    (roundF M sem E F) (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool)
      (s : (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
        (roundF M sem E F)).Q) × Finset 𝔸 × Finset 𝔸),
    O.r = (D, σr, q) ∧ O'.r = (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') ∧
    FitsAt sem σr q.2.1 z ∧ (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F)
      (Tree.go c)).move q B N lb acc q' ∧
    Move sem σr q.2.1 lb σr' q'.2.1 ∧ Fits sem σr' q'.2.1 ∧
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) ∧ K σr σr' q B N lb acc q' ∧
    (sdSys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))).move (O.l,
      O.PL, O.PT) acc s ∧
    Relation.ReflTransGen (fun a b => (sdSys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F)
      G (roundRs G c τ Jr) (roundF M sem E F))).move a false b) s (O'.l, O'.PL, O'.PT) ∧
    PreLink O.θ O.pre O'.pre (q.1.pool = FMap.empty) D O.l.1
  sn : O'.sn = O.sn
  θ : ∀ a ∈ O.r.1, O.θ a ∈ O.l.1 → O'.θ a = O.θ a

def OLMvR (own : W → Finset 𝔸) (O O' : OLRd M sem E G F c τ Jr) : Prop :=
  OLMv own (fun _ _ q B N lb _ q' => ∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
    BsThr M sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ q') O O'

def OLMvE (own : W → Finset 𝔸) (O O' : OLRd M sem E G F c τ Jr) : Prop :=
  OLMv own (fun σr σr' q B N lb acc q' => (∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
    BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ acc q') ∧
    CopyKept O.θ O.pre O.x σr σr') O O'

def OLMvC (own : W → Finset 𝔸) (O O' : OLRd M sem E G F c τ Jr) : Prop :=
  OLMv own (fun _ _ _ _ _ lb _ _ => ∃ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
    lb = .cont s z p o) O O'

def OLCt (own : W → Finset 𝔸) (t : 𝔸) (O O' : OLRd M sem E G F c τ Jr) : Prop :=
  ∃ O₁ : OLRd M sem E G F c τ Jr, OLSt own t O O₁ ∧ O₁.r.2.1.toTbl = O.r.2.1.toTbl ∧
    O₁.l.2.1.toTbl = O.l.2.1.toTbl ∧ OLMvC own O₁ O'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

inductive S4K (𝔸 : Type u) : Type u
  | ret
  | thr (s : 𝔸) (n : ℕ)
  | env
  | cont
  | begin

def S4El {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    (own : W → Finset 𝔸) (t : 𝔸) (kd : S4K 𝔸)
    (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) (Ls Ls' : List (RdL M sem E G F c τ Jr)) : Prop :=
  match kd with
  | .ret => u' = u ∧ Ls' = Ls
  | .thr s n => n < Ls.length ∧ (sys M sem (Env.liberal M sem E F)).step u u' ∧
      Ls'.length = Ls.length ∧
      (∀ p ∈ Ls[n]?, s ∈ p.1.2.2.1.pool.dom) ∧
      ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ls'.length), Ls'[i].1.1 = Ls[i].1.1 ∧
        (i < n → OLMvR own Ls[i].2 Ls'[i].2) ∧ (i = n → OLSt own s Ls[i].2 Ls'[i].2) ∧
        (n < i → OLMvE own Ls[i].2 Ls'[i].2)
  | .env => (∃ acc, (sys M sem (Env.liberal M sem E F)).move u acc u') ∧ Ls'.length = Ls.length ∧
      ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ls'.length), Ls'[i].1.1 = Ls[i].1.1 ∧
        OLMvE own Ls[i].2 Ls'[i].2
  | .cont => u' = u ∧ ∃ p p' : RdL M sem E G F c τ Jr, Ls = [p] ∧ p'.1.1 = p.1.1 ∧
      OLCt own t p.2 p'.2 ∧
      (Ls' = [p'] ∨ ∃ pn : RdL M sem E G F c τ Jr, Ls' = [p', pn] ∧
        OLStartAt t pn.1.1 pn.2 ∧ OLRd.Fwd own pn.2)
  | .begin => u' = u ∧ ∃ (L₀ : List (RdL M sem E G F c τ Jr)) (p p' : RdL M sem E G F c τ Jr),
      L₀ ≠ [] ∧ Ls = L₀ ++ [p] ∧ p'.1.1 = p.1.1 ∧ OLCt own t p.2 p'.2 ∧
      (Ls' = L₀ ++ [p'] ∨ ∃ pn : RdL M sem E G F c τ Jr, Ls' = L₀ ++ [p', pn] ∧
        OLStartAt t pn.1.1 pn.2 ∧ OLRd.Fwd own pn.2)

def StMvK {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] (M : Machine 𝔸 S W)
    (sem : Fml → Set (Part 𝔸 W Fml)) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (kd : S4K 𝔸)
    (q : (Env.goOn M sem E F (Tree.go c)).Q) (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A))
    (acc : Bool) (q' : (Env.goOn M sem E F (Tree.go c)).Q) : Prop :=
  match kd with
  | .thr _ n => 0 < n ∧ ∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
      BsThr M sem (Env.liberal M sem E F) q B N l₀ q'
  | .env => ∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
      BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q'
  | .cont => ∃ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont s z p o
  | _ => False

def StTrK (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (kd : S4K 𝔸)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  (kd = .begin ∧ θ' = θ ∧ pre' = pre ∧ x' = x ∧ r' = r ∧ l' = l) ∨
  ((kd = .ret ∨ ∃ s, kd = .thr s 0) ∧ (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' ∧
    (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧
    l'.2.2 = l.2.2 ∧ pre' = pre ∧ x' = x ∧ ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∨
  ∃ (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool)
      (s : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    r = (D, σr, q) ∧ r' = (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') ∧ FitsAt sem σr q.2.1 z ∧
    (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' ∧
    Move sem σr q.2.1 lb σr' q'.2.1 ∧ Fits sem σr' q'.2.1 ∧
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) ∧ StMvK M sem F c kd q B N lb acc q' ∧
    (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
    Relation.ReflTransGen (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
    (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) ∧ PreLink θ pre pre' (q.1.pool = FMap.empty) D l.1

structure S4Ctx (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')
    (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop where
  hyp : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ
  fwd : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l
  inv : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l
  st : StTrK M sem E G Rs F c kd θ pre x r l θ' pre' x' r' l'
  fwd' : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre' gh' x' r' l'
  fr' : S4Fr M sem E own G F Jr J c τ sd t ot u' Ls' r'
  el : S4El own t kd u u' Ls Ls'

def S4DkI2Ok (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    S4I2 M sem E G F Jr c c' τ t Ls' ∧
      S4I2k M sem E G F Jr c c' τ t θ' pre' Ls'.tail

def S4DkI3Ok (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    S4I3 M sem E G F Jr c c' τ t θ' x'.env.free Ls'

def S4DkI5Ok (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    S4I5 M sem E G F Jr c τ θ' pre' x' x'.env.free r'.2.1 Ls'

def S4DkI6Ok (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    S4I6 M sem E G F Jr c τ Ls' ∧
      OwnSided M sem E G F Jr c τ θ' pre' x' Ls'.tail

/-- Preservation obligation for (I4). The dirty-copy condition admits
cycles, the obstruction reported by Krishnaswami. -/
def S4DkI4Ok (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    S4I2 M sem E G F Jr c c' τ t Ls' →
    S4I2k M sem E G F Jr c c' τ t θ' pre' Ls'.tail →
    S4I3 M sem E G F Jr c c' τ t θ' x'.env.free Ls' →
    S4I5 M sem E G F Jr c τ θ' pre' x' x'.env.free r'.2.1 Ls' →
    S4I6 M sem E G F Jr c τ Ls' →
    OwnSided M sem E G F Jr c τ θ' pre' x' Ls'.tail →
    S4I4 M sem E G F Jr c τ Ls' ∧
      NoExp sem l'.2.1 ((Env.liberal M sem E F).part x'.env) pre' x'

def S4DkPreOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    PreKn θ' pre' r'.1 l'.1

def S4DkPrivOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml) (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' →
    (∀ a ∈ r'.2.2.1.pool.dom, a ≠ t → θ' a ∈ x'.priv) ∧
      ∀ p ∈ Ls', ∀ a ∈ p.2.r.2.2.1.pool.dom, a ≠ t → p.2.θ a ∈ p.2.x.priv

def S4Begs (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (sd : Finset 𝔸) (t : 𝔸)
    (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q) :
    List (RdL M sem E G F c τ Jr) → List (RdL M sem E G F c τ Jr) → Prop :=
  Relation.ReflTransGen fun La Lb =>
    S4El own t .begin u u La Lb ∧ S4Fr M sem E own G F Jr J c τ sd t ot u Lb r

def S4StepCopyOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    CopyKept θ pre x r.2.1 r'.2.1

def S4StepFrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ (kd : S4K 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (Ls' : List (RdL M sem E G F c τ Jr)),
      (kd = .ret ∨ ∃ s, kd = .thr s 0) ∧
      S4Fr M sem E own G F Jr J c τ sd t ot u' Ls' r' ∧ S4El own t kd u u' Ls Ls'

/-- The guards needed to invoke the S3 move theorem during a stage. -/
def S4MoveHypOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) ∧
    (∀ lz : MvLbl 𝔸 W Fml (Y ⊕ A'),
        RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z) (θ • lb) lz →
      Disjoint lz.given x.env.free) ∧
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml),
        RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q' →
        lb = .node (.stop a p) → θ a ∈ x.priv)

def S4MoveFrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    ∃ Ls₁ : List (RdL M sem E G F c τ Jr), S4Begs M sem E own G F Jr J c τ sd t ot u (D, σr, q) Ls Ls₁ ∧
      ∃ (kd : S4K 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
        (Ls' : List (RdL M sem E G F c τ Jr)),
        StMvK M sem F c kd q B N lb acc q' ∧
        S4Fr M sem E own G F Jr J c τ sd t ot u' Ls' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') ∧
          S4El own t kd u u' Ls₁ Ls'

structure S4First (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (sd : Finset 𝔸) (t : 𝔸) (ot : Option Fml)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) (p : RdL M sem E G F c τ Jr)
    (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (g : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) : Prop where
  fr : S4Fr M sem E own G F Jr J c τ sd t ot u [p] (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty,
    emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
  start : OLStartAt t p.1.1 p.2
  head : p.1.2 = (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
  dD : p.1.1.D = D
  tbl : p.1.1.T = σr.toTbl
  side : ∃ sp : Finset 𝔸,
    Supports (↑sp : Set 𝔸) (Cfg.one p.1.1.T t (c' (τ p.1.1.x)) p.1.1.p p.1.1.o) ∧
    Disjoint sp o.free

def S4FirstFrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
    PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
    (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
    g = (Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F (Tree.go c)) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    StageOk M sem J sd G c c' τ D σr g o →
    ∃ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (p : RdL M sem E G F c τ Jr), S4First M sem E own G F Jr J c c' τ sd t ot u p D σr g o

def S4FirstDkOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
    PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
    (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
    g = (Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F (Tree.go c)) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    StageOk M sem J sd G c c' τ D σr g o →
    ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (p : RdL M sem E G F c τ Jr), S4First M sem E own G F Jr J c c' τ sd t ot u p D σr g o →
      S4Dk M sem E G Rs F Jr c c' τ t [p] 1 [] (LzSt.start S Y g o sn) (D, σr, ((⟨Tbl.nil, FMap.empty,
        FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) (D, σ, Sum.inl (LzSt.start S Y g o sn))

end

end SSA.V76b54c82.SC.Pool
