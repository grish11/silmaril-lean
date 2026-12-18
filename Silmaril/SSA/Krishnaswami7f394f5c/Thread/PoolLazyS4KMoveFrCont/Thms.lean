module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetC.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrCont

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrCont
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
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

theorem mfc_empty {β : Type u} {m : FMap 𝔸 β} (h : m.dom = ∅) : m = FMap.empty :=
  proof_mfc_empty h

theorem mfc_estep {X Q : Type u} {part : Q → Part 𝔸 W Fml}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part a b) :
    ∃ (s : 𝔸) (B N : Finset 𝔸) (z : Part 𝔸 W Fml), FitsAt sem a.2.1 (part a.2.2) z ∧
      Step M sem a.2.1 (part a.2.2) s B N b.2.1 ∧ Disjoint B (a.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      b.1 = a.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ b.2.2 = a.2.2 :=
  proof_mfc_estep h

theorem mfc_emove {X Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv a b) :
    ∃ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml X) (z : Part 𝔸 W Fml),
      FitsAt sem a.2.1 (part a.2.2) z ∧ mv a.2.2 B N lb b.2.2 ∧
      Move sem a.2.1 (part a.2.2) lb b.2.1 (part b.2.2) ∧ Fits sem b.2.1 (part b.2.2) ∧
      Disjoint B (a.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ b.1 = a.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 :=
  proof_mfc_emove h

theorem mfc_b_move {Z : Type u} [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : (W3r M sem E₀ d).b a b) : (sys M sem (E₀.resume M sem d F₀)).move a false b :=
  proof_mfc_b_move h

theorem mfc_ret {X : Type u} [Nominal 𝔸 X] {E₀ : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E₀.Q]
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q} (hv : Valid M sem E₀ Post Sp t w)
    (ho : w.2.1.out = FMap.empty) {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {σ' : Cfg 𝔸 S W Fml X} (hs : Step M sem w.2.1 g s B N σ') (ho' : σ'.out ≠ FMap.empty) :
    s = t ∧ ∃ (x : X) (p : Part 𝔸 W Fml), w.2.1.pool.val t = some (Tree.ret x, p) ∧
      σ' = (w.2.1.dropThr t).putOut t x p :=
  proof_mfc_ret hv ho hs ho'

theorem mfc_frel_tok {Z : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml}
    (hs : v.2.1.pool.val t = some (c, p)) : v.2.2.1.tok.val t = none :=
  proof_mfc_frel_tok h hs

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem mfc_opq_step {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r)
    (hs : (sys M sem (Env.goOn M sem E F (Tree.go c))).step e e') :
    ∃ (s : 𝔸) (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
      Step M sem e.2.1 e.2.2.2.1 s B N e'.2.1 ∧
      (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F)
        (Tree.go c))).step r (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.1, r.2.2) ∧
      FitsAt sem r.2.1 r.2.2.2.1 z ∧ Step M sem r.2.1 r.2.2.2.1 s B N e'.2.1 ∧
      Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      OpaqueRd M sem F c e' (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.1, r.2.2) :=
  proof_mfc_opq_step hO hs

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

theorem mfc_fr_fin {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {p : RdL M sem E G F c τ Jr}
    {rs₀ rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u [p] rs₀)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (he1 : e'.1 = p.1.1)
    (hRd : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u e'.2)
    (hpool : e'.2.2.1.pool = p.1.2.2.1.pool.erase t)
    {y : Y} {g : Part 𝔸 W Fml} (hut : u.2.1.pool.val t = some (Tree.ret y, g))
    (hD : e'.2.1 ⊆ rs.1) (hrs : rs.2 = e'.2.2)
    (hrest : ∀ s, s ∈ r'.2.2.1.pool.dom ↔ s = t) :
    MFFr M sem E own G F Jr J c τ sd t ot u [(e', r')] rs :=
  proof_mfc_fr_fin hFr he1 hRd hpool hut hD hrs hrest

theorem mfc_fr_snoc {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {p : RdL M sem E G F c τ Jr}
    {rs₀ rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u [p] rs₀)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (he1 : e'.1 = p.1.1)
    (hRd : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u e'.2)
    (hpool : e'.2.2.1.pool = p.1.2.2.1.pool.erase t)
    (hD : e'.2.1 ⊆ rs.1) (hrs : rs.2 = e'.2.2)
    (hrest : ∀ s, s ∈ r'.2.2.1.pool.dom ↔ s = t)
    {pn : RdL M sem E G F c τ Jr}
    (hRn : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u ([p].map Prod.fst ++ [pn.1]))
    (hpn : pn.1.2.2.1.pool.dom = {t}) (hpn0 : pn.2.r.2.2.1.pool = FMap.empty)
    (hJn : G ⊆ pn.1.1.D ∧
      Supports (↑pn.1.1.D : Set 𝔸) (Tree.ret pn.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (pn.1.1.x, pn.1.1.p) ∈ J pn.1.1.D) :
    MFFr M sem E own G F Jr J c τ sd t ot u [(e', r'), (pn.1, pn.2.r)] rs :=
  proof_mfc_fr_snoc hFr he1 hRd hpool hD hrs hrest hRn hpn hpn0 hJn

theorem mfContRealOk : MFContRealOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfContRealOk

end

end SSA.V7f394f5c.SC.Pool
