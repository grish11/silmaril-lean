module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMergeB.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrRealA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours Env.liberal LibSt Rd Rounds)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

theorem mfr_drop_ex {α : Type*} (L : List α) (i : ℕ) (P : α → Prop) :
    (∃ p ∈ L.drop (i + 1), P p) ↔ ∃ (j : ℕ) (hj : j < L.length), i < j ∧ P L[j] :=
  proof_mfr_drop_ex L i P

theorem mfr_later_idx {α : Type*} (L : List α) (Q : α → List α → Prop)
    (h : ∀ (i : ℕ) (hi : i < L.length), Q L[i] (L.drop (i + 1))) :
    ∀ (L₁ L₂ : List α) (p : α), L = L₁ ++ p :: L₂ → Q p L₂ :=
  proof_mfr_later_idx L Q h

theorem mfr_idx_later {α : Type*} (L : List α) (Q : α → List α → Prop)
    (h : ∀ (L₁ L₂ : List α) (p : α), L = L₁ ++ p :: L₂ → Q p L₂) :
    ∀ (i : ℕ) (hi : i < L.length), Q L[i] (L.drop (i + 1)) :=
  proof_mfr_idx_later L Q h

theorem mfr_later_abs {𝔸 : Type*} [DecidableEq 𝔸] {len i : ℕ} {P P' : ℕ → Finset 𝔸}
    {U U' R R' : Finset 𝔸} {t : 𝔸} (hi : i < len)
    (hcov : ∀ a ∈ U, (∃ j < len, a ∈ P j) ∨ a = t)
    (hcov' : ∀ a ∈ U', (∃ j < len, a ∈ P' j) ∨ a = t)
    (hmem : ∀ j < len, P j ⊆ U) (hmem' : ∀ j < len, P' j ⊆ U')
    (hap : ∀ j < len, ∀ k < len, j ≠ k → Disjoint (P j) (P k))
    (hap' : ∀ j < len, ∀ k < len, j ≠ k → Disjoint (P' j) (P' k))
    (hsame : ∀ j ≤ i, P' j = P j) (htU : t ∈ U) (htU' : t ∈ U')
    (hR : ∀ a, a ∈ R ↔ (∃ j < len, i < j ∧ a ∈ P j) ∨ (a = t ∧ ∀ j < len, t ∉ P j))
    (hR' : ∀ a, a ∈ R' ↔ a ∈ U' ∧ a ∉ P' i ∧ (a ∈ U → a ∉ P i → a ∈ R)) :
    ∀ a, a ∈ R' ↔ (∃ j < len, i < j ∧ a ∈ P' j) ∨ (a = t ∧ ∀ j < len, t ∉ P' j) :=
  proof_mfr_later_abs hi hcov hcov' hmem hmem' hap hap' hsame htU htU' hR hR'

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem mfr_step_out_new {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {a : 𝔸} (ha : a ∈ σ'.out.dom) (hna : a ∉ σ.out.dom) :
    ∃ x p, σ.pool.val s = some (Tree.ret x, p) :=
  proof_mfr_step_out_new h ha hna

theorem mfr_step_mem {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ')
    (hns : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
      (p : Part 𝔸 W Fml), σ.pool.val s ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (ho : σ'.out.val s = none) : s ∈ σ'.pool.dom :=
  proof_mfr_step_mem h hns ho

theorem mfr_bstep_ret {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') {y : X} {p : Part 𝔸 W Fml}
    (hs : σ₂.pool.val s = some (Tree.ret y, p)) : σ₂'.out.val s = some (y, p) :=
  proof_mfr_bstep_ret h hs

theorem mfr_move_out {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hl : ∀ s x p o, l ≠ .cont s x p o) : σ'.out = σ.out :=
  proof_mfr_move_out h hl

theorem mfr_bsEnv_pool {E₀ : SSA.Pool.Env 𝔸 W Fml X} {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E₀.Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (h : BsEnv sem E₀ x B N l acc x') :
    x'.1.pool = x.1.pool :=
  proof_mfr_bsEnv_pool h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
  {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}

theorem mfr_frel_dom (h : FRelOf sem E₀ I d u v) (a : 𝔸) :
    a ∈ v.2.2.1.pool.dom ↔ a ∈ u.2.1.pool.dom ∧ a ∉ v.2.1.pool.dom :=
  proof_mfr_frel_dom h a

theorem mfr_frel_mem (h : FRelOf sem E₀ I d u v) {a : 𝔸} (ha : a ∈ v.2.1.pool.dom) :
    a ∈ u.2.1.pool.dom :=
  proof_mfr_frel_mem h ha

theorem mfr_frel_fits (h : FRelOf sem E₀ I d u v) : Fits sem v.2.1 v.2.2.2.1 :=
  proof_mfr_frel_fits h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem mfr_mvRd {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (h : MfrCore sem M E F c K e'.2 r r') (he : e'.1 = e.1)
    (hJ : ∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p)
    (ho : r'.2.2.1.out = FMap.empty)
    (hkp : r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty)
    (ho' : r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) :
    MFMvRd M sem E F c Jr K e e' r r' :=
  proof_mfr_mvRd h he hJ ho hkp ho'

theorem mfr_opq_thr {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hW : NomSepAlg.W1 𝔸 W) (hO : OpaqueRd M sem F c e r)
    (hg₁ : BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1)
    (hpo : Disjoint e.2.2.1.pool.dom e.2.2.1.out.dom) (htk : e.2.2.2.1.2.2.2.dom ⊆ e.1)
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml (Y ⊕ A)}
    {l₀ : MvLbl 𝔸 W Fml Y}
    (hF : FitsAt sem e.2.1 e.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hst : BStep M sem e.2.2.1 s B N l₀ σ₂')
    (hg₁' : BigJoin (σ₂'.part ((Env.liberal M sem E F).part e.2.2.2.2)) σ₂'.slots g₁')
    (hmv : Move sem e.2.1 e.2.2.2.1 l σ₁' g₁') (hfit : Fits sem σ₁' g₁')
    (hd : Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    (s ∈ r.2.2.1.pool.dom → ∃ r', MfrCore sem M E F c (MFKR M sem E F c)
        (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', e.2.2.2.2)) r r' ∧
      ∀ a, a ∈ r'.2.2.1.pool.dom ↔
        a ∈ σ₂'.pool.dom ∧ (a ∈ e.2.2.1.pool.dom → a ∈ r.2.2.1.pool.dom)) ∧
    (s ∉ r.2.2.1.pool.dom → ∃ r', MfrCore sem M E F c (MFKE M sem E F c)
        (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', e.2.2.2.2)) r r' ∧
      r'.2.2.1 = r.2.2.1) :=
  proof_mfr_opq_thr hW hO hg₁ hpo htk hF hl hst hg₁' hmv hfit hd

theorem mfr_opq_env {G : Finset 𝔸} {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hN : (Env.liberal M sem E F).Named G) (hO : OpaqueRd M sem F c e r)
    (hg₁ : BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1)
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A)} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hF : FitsAt sem e.2.1 e.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hbs : BsEnv sem (Env.liberal M sem E F) e.2.2 B N l₀ acc x')
    (hmv : Move sem e.2.1 e.2.2.2.1 l σ₁' x'.2.1) (hfit : Fits sem σ₁' x'.2.1)
    (hd : Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    ∃ r', MfrCore sem M E F c (MFKE M sem E F c) (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') r r' ∧
      r'.2.2.1.pool = r.2.2.1.pool :=
  proof_mfr_opq_env hN hO hg₁ hF hl hbs hmv hfit hd

theorem mfr_stRd {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e.2 r) {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hF : FitsAt sem e.2.2.1 e.2.2.2.2.1 z) (hst : Step M sem e.2.2.1 e.2.2.2.2.1 s B N e'.2.2.1)
    (hd : Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1))
    (h1 : e'.2.1 = e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1) (h2 : e'.2.2.2 = e.2.2.2) (he : e'.1 = e.1)
    (ho : e'.2.2.1.out = FMap.empty) :
    MFStRd M sem E F c s e e' r (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.2.1, r.2.2) :=
  proof_mfr_stRd hO hF hst hd h1 h2 he ho

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {F₀ : E₀.Q → Prop}

theorem mfr_merge_thr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {σ₁' : Cfg 𝔸 S W Fml Z} {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hR : FRelOf sem E₀ (Sound M sem E₀) d u v)
    (hF : FitsAt sem v.2.1 v.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hbs : BStep M sem v.2.2.1 s B N l₀ σ₂')
    (hside' : BigJoin (σ₂'.part (E₀.part v.2.2.2.2)) σ₂'.slots g₁')
    (hacc : acc = true → F₀ v.2.2.2.2)
    (hmv : Move sem v.2.1 v.2.2.2.1 l σ₁' g₁') (hfit₁ : Fits sem σ₁' g₁')
    (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (N' N₀ : Finset 𝔸),
      FitsAt sem u.2.1 (E₀.part u.2.2) z ∧ Step M sem u.2.1 (E₀.part u.2.2) s B N' σ' ∧
      Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ BStep M sem v.2.2.1 s B N₀ l₀ σ₂' ∧ N₀ ⊆ N ∧
      v.2.2.2.2 = u.2.2 ∧
      (sys M sem (E₀.resume M sem d F₀)).move v acc
        (v.1 ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', v.2.2.2.2)) ∧
      FRelOf sem E₀ (Sound M sem E₀) d (u.1 ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        (v.1 ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', v.2.2.2.2)) :=
  proof_mfr_merge_thr hW hM hR hF hl hbs hside' hacc hmv hfit₁ hd

theorem mfr_merge_env {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {σ₁' : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q} {z : Part 𝔸 W Fml}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hR : FRelOf sem E₀ (Sound M sem E₀) d u v)
    (hF : FitsAt sem v.2.1 v.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hbe : BsEnv sem E₀ v.2.2 B N l₀ acc x')
    (hmv : Move sem v.2.1 v.2.2.2.1 l σ₁' x'.2.1) (hfit₁ : Fits sem σ₁' x'.2.1)
    (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (l' : MvLbl 𝔸 W Fml Y),
      FitsAt sem u.2.1 (E₀.part u.2.2) z ∧ E₀.move u.2.2 B N l' acc x'.2.2 ∧
      Move sem u.2.1 (E₀.part u.2.2) l' σ' (E₀.part x'.2.2) ∧ Fits sem σ' (E₀.part x'.2.2) ∧
      Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      (sys M sem (E₀.resume M sem d F₀)).move v acc (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') ∧
      FRelOf sem E₀ (Sound M sem E₀) d (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', x'.2.2)
        (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') :=
  proof_mfr_merge_env hR hF hl hbe hmv hfit₁ hd

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A Q : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

theorem mfrP_lt {L : List (Rd 𝔸 S W Fml Y A Q)} {j : ℕ} (h : j < L.length) :
    mfrP L j = L[j].2.2.1.pool.dom :=
  proof_mfrP_lt h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A Q : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q} {L : List (Rd 𝔸 S W Fml Y A Q)}

theorem mfr_col_apart (hC : Colours t u L) :
    ∀ j < L.length, ∀ k < L.length, j ≠ k → Disjoint (mfrP L j) (mfrP L k) :=
  proof_mfr_col_apart hC

theorem mfr_col_cover (hC : Colours t u L) :
    ∀ a ∈ u.2.1.pool.dom, (∃ j < L.length, a ∈ mfrP L j) ∨ a = t :=
  proof_mfr_col_cover hC

theorem mfr_col_last (hC : Colours t u L) : ∀ j < L.length, t ∈ mfrP L j → j + 1 = L.length :=
  proof_mfr_col_last hC

theorem mfr_colours_head {a b : Rd 𝔸 S W Fml Y A Q} {L₀ : List (Rd 𝔸 S W Fml Y A Q)}
    (hC : Colours t u (a :: L₀)) (hb : b.2.2.1.pool = a.2.2.1.pool) : Colours t u (b :: L₀) :=
  proof_mfr_colours_head hC hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (Rd 𝔸 S W Fml Y A E.Q)}

theorem mfr_rounds_mem (hR : Rounds M sem E c F Mid Sp t o D₀ u L) :
    ∀ j < L.length, mfrP L j ⊆ u.2.1.pool.dom :=
  proof_mfr_rounds_mem hR

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'} {t : 𝔸} {ot : Option Fml}

theorem mfr_fr {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hsd : sd ⊆ G)
    (hR : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u' (Ps.map Prod.fst))
    (hC : Colours t u' (Ps.map Prod.fst))
    (hhead : ∃ p ∈ Ps.head?, ∃ v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
      (v = p.1.2 ∨ (Ps.tail = [] ∧ rs.2.1.out ≠ FMap.empty ∧
        (sys M sem (Env.goOn M sem E F (Tree.go c))).step p.1.2 v)) ∧
      v.1 ⊆ rs.1 ∧ rs.2 = v.2)
    (hlater : ∀ (i : ℕ) (hi : i < Ps.length) (a : 𝔸), a ∈ Ps[i].2.2.2.1.pool.dom ↔
      (∃ (j : ℕ) (hj : j < Ps.length), i < j ∧ a ∈ Ps[j].1.2.2.1.pool.dom) ∨
      (a = t ∧ t ∈ u'.2.1.pool.dom ∧ ∀ (j : ℕ) (hj : j < Ps.length), t ∉ Ps[j].1.2.2.1.pool.dom))
    (htin : t ∈ u'.2.1.pool.dom)
    (hstart : ∀ p ∈ Ps, G ⊆ p.1.1.D ∧
      Supports (↑p.1.1.D : Set 𝔸) (Tree.ret p.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (p.1.1.x, p.1.1.p) ∈ J p.1.1.D) :
    MFFr M sem E own G F Jr J c τ sd t ot u' Ps rs :=
  proof_mfr_fr hsd hR hC hhead hlater htin hstart

theorem mfr_opq_eq {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r) : r.2.1 = e.2.1 :=
  proof_mfr_opq_eq hO

theorem mfr_opq_rest {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r) :
    (∀ a x, r.2.2.1.pool.val a = some x → e.2.2.1.pool.val a = some x) ∧
    r.2.2.1.out.dom ⊆ e.2.2.1.out.dom :=
  proof_mfr_opq_rest hO

theorem mfr_round_thr {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q} {s : 𝔸}
    (hW : NomSepAlg.W1 𝔸 W) (hO : OpaqueRd M sem F c e.2 r)
    (hrel : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u e.2)
    (hyp : RdOpqHyp sem M E F e.2) (hT : MfrThr sem M E F s e e')
    (hrel' : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u'
      e'.2) :
    ∃ r', OpaqueRd M sem F c e'.2 r' ∧
      (s ∈ r.2.2.1.pool.dom → MfrCore sem M E F c (MFKR M sem E F c) e'.2 r r' ∧
        ∀ a, a ∈ r'.2.2.1.pool.dom ↔
          a ∈ e'.2.2.2.1.pool.dom ∧ (a ∈ e.2.2.2.1.pool.dom → a ∈ r.2.2.1.pool.dom)) ∧
      (s ∈ e.2.2.1.pool.dom → MFStRd M sem E F c s e e' r r' ∧ r'.2.2 = r.2.2) ∧
      (s ∉ r.2.2.1.pool.dom → s ∉ e.2.2.1.pool.dom →
        MfrCore sem M E F c (MFKE M sem E F c) e'.2 r r' ∧ r'.2.2.1 = r.2.2.1) :=
  proof_mfr_round_thr hW hO hrel hyp hT hrel'

theorem mfr_round_env {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hN : (Env.liberal M sem E F).Named G) (hO : OpaqueRd M sem F c e.2 r)
    (hyp : RdOpqHyp sem M E F e.2) (hT : MfrEnv sem M E F e e')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (hrel' : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u'
      e'.2) :
    ∃ r', MfrCore sem M E F c (MFKE M sem E F c) e'.2 r r' ∧
      r'.2.2.1.pool = r.2.2.1.pool :=
  proof_mfr_round_env hN hO hyp hT hrel'

end

end SSA.V7f394f5c.SC.Pool
