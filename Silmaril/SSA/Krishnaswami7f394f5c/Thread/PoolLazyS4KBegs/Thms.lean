module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrCont.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KBegs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KBegs
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd RoundAt Rounds)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem s4b_bstep_tree {X : Type u} {σ₂ σ' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ') :
    ∃ (T : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml), σ₂.pool.val s = some (T, p) ∧
      T ≠ ⊥ :=
  proof_s4b_bstep_tree h

theorem s4b_cut {α : Type u} {L₀ L₁ L₂ : List α} {a b x : α}
    (h : L₀ ++ [a, b] = L₁ ++ x :: L₂) :
    (∃ L₃, L₀ = L₁ ++ x :: L₃ ∧ L₂ = L₃ ++ [a, b]) ∨ (L₁ = L₀ ∧ x = a ∧ L₂ = [b]) ∨
      (L₁ = L₀ ++ [a] ∧ x = b ∧ L₂ = []) :=
  proof_s4b_cut h

theorem s4b_mem2 {α : Type u} {x a b : α} (h : x ∈ [a, b]) : x = a ∨ x = b :=
  proof_s4b_mem2 h

theorem s4b_mem_a {α : Type u} {L : List α} {a b : α} : a ∈ L ++ [a, b] :=
  proof_s4b_mem_a

theorem s4b_mem_b {α : Type u} {L : List α} {a b : α} : b ∈ L ++ [a, b] :=
  proof_s4b_mem_b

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

theorem s4b_round (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {Ls : List (RdL M sem E G F c τ Jr)}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls rs) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) (hρ0 : p.2.r.2.2.1.pool = FMap.empty) {x : Y ⊕ A} {g : Part 𝔸 W Fml}
    (hpt : p.1.2.2.1.pool.val t = some (Tree.ret x, g)) (hJx : Jr x g) :
    ∃ (e₁ e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
      (r₁ r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
      MFStRd M sem E F c t p.1 e₁ p.2.r r₁ ∧ r₁.2.1.toTbl = p.2.r.2.1.toTbl ∧
      MFMvRd M sem E F c Jr (MFKC M sem E F c t) e₁ e' r₁ r' ∧ e'.1 = p.1.1 ∧
      RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
        (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u e'.2 ∧
      e'.2.2.1.pool = p.1.2.2.1.pool.erase t ∧ (∀ s, s ∈ r'.2.2.1.pool.dom ↔ s = t) :=
  proof_s4b_round H hFr hp hρ0 hpt hJx

theorem s4b_fr {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {L₀ : List (RdL M sem E G F c τ Jr)} {p p' pn : RdL M sem E G F c τ Jr}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p]) rs) (hL₀ : L₀ ≠ [])
    (htp : t ∈ p.1.2.2.1.pool.dom) (he1 : p'.1.1 = p.1.1)
    (hRd : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t p'.1.1 u p'.1.2)
    (hpool : p'.1.2.2.1.pool = p.1.2.2.1.pool.erase t)
    (hok' : OLOk M sem own G F c τ Jr t p'.1 p'.2)
    (hrest : ∀ s, s ∈ p'.2.r.2.2.1.pool.dom ↔ s = t)
    (hRn : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u
      ((L₀ ++ [p]).map Prod.fst ++ [pn.1]))
    (hpn : pn.1.2.2.1.pool.dom = {t}) (hpn0 : pn.2.r.2.2.1.pool = FMap.empty)
    (hJn : G ⊆ pn.1.1.D ∧
      Supports (↑pn.1.1.D : Set 𝔸) (Tree.ret pn.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (pn.1.1.x, pn.1.1.p) ∈ J pn.1.1.D)
    (hOL : OLOk M sem own G F c τ Jr t pn.1 pn.2) :
    S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p', pn]) rs :=
  proof_s4b_fr hFr hL₀ htp he1 hRd hpool hok' hrest hRn hpn hpn0 hJn hOL

theorem s4b_begin (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {L₀ : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p]) rs) (hL₀ : L₀ ≠ [])
    {x' : A} {g : Part 𝔸 W Fml} (hpt : p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), g)) :
    ∃ p' pn : RdL M sem E G F c τ Jr,
      S4El own t .begin u u (L₀ ++ [p]) (L₀ ++ [p', pn]) ∧
      S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p', pn]) rs ∧
      (∀ q ∈ L₀ ++ [p'], t ∉ q.1.2.2.1.pool.dom) ∧ pn.1.2.2.1.pool.val t = some (c x', g) :=
  proof_s4b_begin hlink H hFr hL₀ hpt

theorem s4b_silent (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (q : (Env.goOn M sem E F (Tree.go c)).Q) (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A))
    {x' x'' : A} (hsil : Tree.Silent c x' x'') (hnr : ∀ x₁, c x'' ≠ Tree.ret (Sum.inr x₁)) :
    ∀ {L₀ : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr} {g : Part 𝔸 W Fml},
      S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p]) rs → L₀ ≠ [] →
      p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), g) →
      ∃ Ls₁ : List (RdL M sem E G F c τ Jr),
        S4Begs M sem E own G F Jr J c τ sd t ot u rs (L₀ ++ [p]) Ls₁ ∧
        S4Ready M sem E G F c τ Jr t Ls₁ q B N lb :=
  proof_s4b_silent hlink H q B N lb hsil hnr

theorem s4BegsFrOk (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4BegsFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4BegsFrOk hlink

end

end SSA.V7f394f5c.SC.Pool
