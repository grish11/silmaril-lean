module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd Rounds)
open _root_.SSA.V2a3fbcd1.SC.Pool (SafeActs)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt RdL S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A']

abbrev MFKR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) :
    Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop :=
  fun _ _ q B N lb _ q' => ∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
    BsThr M sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ q'

abbrev MFKE (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) :
    Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop :=
  fun _ _ q B N lb acc q' => ∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
    BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ acc q'

abbrev MFKC (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (t : 𝔸) :
    Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop :=
  fun _ _ _ _ _ lb _ _ => ∃ (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
    lb = .cont t z p o

def MFMvRd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop)
    (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q) : Prop :=
  e'.1 = e.1 ∧
  ∃ (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool),
    r = (D, σr, q) ∧ r' = (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') ∧
    FitsAt sem σr q.2.1 z ∧
    (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).move
      q B N lb acc q' ∧
    Move sem σr q.2.1 lb σr' q'.2.1 ∧ Fits sem σr' q'.2.1 ∧
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) ∧ K σr σr' q B N lb acc q' ∧
    OpaqueRd M sem F c e'.2 r' ∧
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) ∧
    q'.1.out = FMap.empty ∧ (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) ∧
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty)

def MFStRd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (s : 𝔸) (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q) : Prop :=
  e'.1 = e.1 ∧
  (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c))).step r r' ∧
  (∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
    FitsAt sem r.2.1 r.2.2.2.1 z ∧ Step M sem r.2.1 r.2.2.2.1 s B N r'.2.1 ∧
    Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ r'.1 = r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
    r'.2.2 = r.2.2) ∧
  OpaqueRd M sem F c e'.2 r' ∧ (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty)

def MFRdDk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸) (Ls : List (RdL M sem E G F c τ Jr)) : Prop :=
  ∀ p ∈ Ls, NoExp sem p.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.x.env) p.2.pre p.2.x ∧
    ∀ a ∈ p.2.r.2.2.1.pool.dom, a ≠ t → p.2.θ a ∈ p.2.x.priv

abbrev MFReady (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸) (Ls : List (RdL M sem E G F c τ Jr))
    (q : (Env.goOn M sem E F (Tree.go c)).Q) (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) :
    Prop :=
  S4Ready M sem E G F c τ Jr t Ls q B N lb

def MFFr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (sd : Finset 𝔸) (t : 𝔸)
    (ot : Option Fml) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q)))
    (rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q) : Prop :=
  ∀ Ls' : List (RdL M sem E G F c τ Jr), Ls'.map (fun p => (p.1, p.2.r)) = Ps →
    (∀ p ∈ Ls', OLOk M sem own G F c τ Jr t p.1 p.2) →
    S4Fr M sem E own G F Jr J c τ sd t ot u' Ls' rs

def MFElR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (kd : S4K 𝔸)
    (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))) : Prop :=
  match kd with
  | .thr s n => n < Ls.length ∧ (sys M sem (Env.liberal M sem E F)).step u u' ∧
      Ps.length = Ls.length ∧ (∀ p ∈ Ls[n]?, s ∈ p.1.2.2.1.pool.dom) ∧
      ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ps.length),
        (i < n → MFMvRd M sem E F c Jr (MFKR M sem E F c) Ls[i].1 Ps[i].1 Ls[i].2.r Ps[i].2) ∧
        (i = n → MFStRd M sem E F c s Ls[i].1 Ps[i].1 Ls[i].2.r Ps[i].2) ∧
        (n < i → MFMvRd M sem E F c Jr (MFKE M sem E F c) Ls[i].1 Ps[i].1 Ls[i].2.r Ps[i].2)
  | .env => (∃ acc, (sys M sem (Env.liberal M sem E F)).move u acc u') ∧ Ps.length = Ls.length ∧
      ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ps.length),
        MFMvRd M sem E F c Jr (MFKE M sem E F c) Ls[i].1 Ps[i].1 Ls[i].2.r Ps[i].2
  | _ => False

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable (M) (sem) (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
  (G : Finset 𝔸) (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
  (F : E.Q → Prop) (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
  (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
  (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
  (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')

def MFRealOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls₁ : List (RdL M sem E G F c τ Jr))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q) →
    MFReady M sem E G F c τ Jr t Ls₁ q B N lb →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb ≠ .cont s zz p o) →
    ∃ (kd : S4K 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))),
      StMvK M sem F c t kd q B N lb acc q' ∧ MFElR M sem E G F c τ Jr kd u u' Ls₁ Ps ∧
      MFFr M sem E own G F Jr J c τ sd t ot u' Ps (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')

def MFContRealOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls₁ : List (RdL M sem E G F c τ Jr))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q) →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∃ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont s zz p o) →
    (∃ (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont t zz p o) ∧
    ∃ p : RdL M sem E G F c τ Jr, Ls₁ = [p] ∧
    ∃ (e₁ e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
      (r₁ r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
      MFStRd M sem E F c t p.1 e₁ p.2.r r₁ ∧ r₁.2.1.toTbl = p.2.r.2.1.toTbl ∧
      MFMvRd M sem E F c Jr (MFKC M sem E F c t) e₁ e' r₁ r' ∧
      (MFFr M sem E own G F Jr J c τ sd t ot u [(e', r')] (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') ∨
        ∃ (x' : A) (g : Part 𝔸 W Fml),
          p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), g) ∧
          ∀ pn : RdL M sem E G F c τ Jr,
            Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
              (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u
              (Ls₁.map Prod.fst ++ [pn.1]) →
            pn.1.1.x = x' → pn.1.1.p = g → pn.1.1.D = u.1 →
            pn.1.2 = (pn.1.1.D, Cfg.one pn.1.1.T t (c pn.1.1.x) pn.1.1.p pn.1.1.o, pn.1.1.rest) →
            OLStartAt t pn.1.1 pn.2 →
            MFFr M sem E own G F Jr J c τ sd t ot u [(e', r'), (pn.1, pn.2.r)]
              (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q'))

def MFContLinkOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (e e₁ e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O : OLRd M sem E G F c τ Jr)
    (r₁ r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
    OLOk M sem own G F c τ Jr t e O →
    NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x →
    SafeActs M O.l.2.1 →
    MFStRd M sem E F c t e e₁ O.r r₁ → r₁.2.1.toTbl = O.r.2.1.toTbl →
    MFMvRd M sem E F c Jr (MFKC M sem E F c t) e₁ e' r₁ r' →
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLCt own t O O' ∧
      OLOk M sem own G F c τ Jr t e' O'

def MFRetLinkOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (e e₁ : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O : OLRd M sem E G F c τ Jr)
    (r₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
    OLOk M sem own G F c τ Jr t e O →
    NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x →
    SafeActs M O.l.2.1 →
    MFStRd M sem E F c t e e₁ O.r r₁ → r₁.2.1.toTbl = O.r.2.1.toTbl →
    ∃ O₁ : OLRd M sem E G F c τ Jr, O₁.r = r₁ ∧ OLSt own t O O₁ ∧
      O₁.l.2.1.toTbl = O.l.2.1.toTbl ∧ OLOk M sem own G F c τ Jr t e₁ O₁

end

end SSA.V7f394f5c.SC.Pool
