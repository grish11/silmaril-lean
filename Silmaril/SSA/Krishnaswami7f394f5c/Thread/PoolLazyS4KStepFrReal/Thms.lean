module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyPush.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFrReal

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KStepFrReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours RStart Rd RoundAt Rounds)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem estep_down {E₀ : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E₀.Q] {D D₀ : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E₀.Q} {r' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q}
    (h : (sys M sem E₀).step (D, σ, q) r') (hD : D₀ ⊆ D) :
    ∃ w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q,
      (sys M sem E₀).step (D₀, σ, q) w ∧ w.1 ⊆ r'.1 ∧ w.2 = r'.2 :=
  proof_estep_down h hD

theorem frel_fits {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) : Fits sem v.2.1 v.2.2.2.1 :=
  proof_frel_fits h

theorem sfr_pool_mem {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) (a : 𝔸) :
    a ∈ v.2.1.pool.dom ↔ a ∈ u.2.1.pool.dom ∧ a ∉ v.2.2.1.pool.dom :=
  proof_sfr_pool_mem h a

theorem colours_of_doms {Q : Type u} {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q}
    {L L' : List (Rd 𝔸 S W Fml Y A Q)} (hC : Colours t u L)
    (h : List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A Q => e.2.2.1.pool.dom = e'.2.2.1.pool.dom)
      L L') : Colours t u L' :=
  proof_colours_of_doms hC h

theorem sfr_zip {α β γ : Type*} {R : α → β → Prop} {R' : α → γ → Prop} {P : β → γ → Prop} :
    ∀ {L : List α} {L₁ : List β} {L₂ : List γ}, List.Forall₂ R L L₁ → List.Forall₂ R' L L₂ →
      (∀ a ∈ L, ∀ b c, R a b → R' a c → P b c) → List.Forall₂ P L₁ L₂ :=
  proof_sfr_zip

omit [Nominal 𝔸 X] in
theorem sfr_step_stays {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hnr : ∀ y p, σ.pool.val s ≠ some (Tree.ret y, p))
    (hns : ∀ κ p, σ.pool.val s ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    s ∈ σ'.pool.dom :=
  proof_sfr_step_stays h hnr hns

theorem sfr_merge {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml Z}
    (hR : FRelOf sem E₀ (Sound M sem E₀) d u v)
    (hF₁ : FitsAt sem v.2.1 v.2.2.2.1 z) (hs₁ : Step M sem v.2.1 v.2.2.2.1 s B N σ₁')
    (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1))
    (hnr : ∀ y p, v.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ σ' : Cfg 𝔸 S W Fml Y, FitsAt sem u.2.1 (E₀.part u.2.2) z ∧
      Step M sem u.2.1 (E₀.part u.2.2) s B N σ' ∧ Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      (sys M sem (E₀.resume M sem d F₀)).step v (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', v.2.2) ∧
      FRelOf sem E₀ (Sound M sem E₀) d (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', v.2.2) :=
  proof_sfr_merge hR hF₁ hs₁ hd hnr

theorem sfr_later (hW : NomSepAlg.W1 𝔸 W) {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F₀ : E₀.Q → Prop}
    {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {st : RStart 𝔸 S W Fml Y A E₀.Q}
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E₀.Q}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (h : RoundAt M sem E₀ c F₀ Mid Sp t st (D, σ, q) e) (hS : Sound M sem E₀ (D, σ, q))
    (hS' : Sound M sem E₀ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q)) (hz : supp (𝔸 := 𝔸) z.1 ⊆ D)
    (hF : FitsAt sem σ (E₀.part q) z) (hst : Step M sem σ (E₀.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hs : s ∉ e.2.1.pool.dom) :
    ∃ e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q),
      RoundAt M sem E₀ c F₀ Mid Sp t st (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q) e' ∧
      e'.2.1.pool = e.2.1.pool ∧
      ∃ (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
        (l : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y) (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)),
        e' = (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', e.2.2.2.2)) ∧
        FitsAt sem e.2.1 e.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
        BStep M sem e.2.2.1 s B N l₀ σ₂' ∧
        BigJoin (σ₂'.part (E₀.part e.2.2.2.2)) σ₂'.slots g₁' ∧
        Move sem e.2.1 e.2.2.2.1 l σ₁' g₁' ∧ Fits sem σ₁' g₁' ∧
        Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1) :=
  proof_sfr_later hW h hS hS' hz hF hst hd hs

theorem sfr_core (hW : NomSepAlg.W1 𝔸 W) {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F₀ : E₀.Q → Prop}
    {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {e₀ : Rd 𝔸 S W Fml Y A E₀.Q} {L : List (Rd 𝔸 S W Fml Y A E₀.Q)}
    (hR : Rounds M sem E₀ c F₀ Mid Sp t o D₀ u (e₀ :: L)) (hC : Colours t u (e₀ :: L))
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    (hF : FitsAt sem e₀.2.2.1 e₀.2.2.2.2.1 z)
    (hst : Step M sem e₀.2.2.1 e₀.2.2.2.2.1 s B N σ₁')
    (hd : Disjoint B (e₀.2.1 ∪ supp (𝔸 := 𝔸) z.1))
    (hnr : ∀ y p, e₀.2.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (L' : List (Rd 𝔸 S W Fml Y A E₀.Q)),
      Step M sem u.2.1 (E₀.part u.2.2) s B N σ' ∧ Disjoint B u.1 ∧
      (sys M sem E₀).step u (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2) ∧
      Rounds M sem E₀ c F₀ Mid Sp t o D₀ (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        ((e₀.1, (e₀.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', e₀.2.2.2)) :: L') ∧
      Colours t (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        ((e₀.1, (e₀.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', e₀.2.2.2)) :: L') ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E₀.Q => e'.1 = e.1 ∧
        e'.2.2.1.pool = e.2.2.1.pool ∧
        ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
          (l : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y) (σ' : Cfg 𝔸 S W Fml (Y ⊕ A)),
          e'.2 = (e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', (σ₂', g₁', e.2.2.2.2.2)) ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BStep M sem e.2.2.2.1 s B N l₀ σ₂' ∧
          BigJoin (σ₂'.part (E₀.part e.2.2.2.2.2)) σ₂'.slots g₁' ∧
          Move sem e.2.2.1 e.2.2.2.2.1 l σ' g₁' ∧ Fits sem σ' g₁' ∧
          Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1)) L L' :=
  proof_sfr_core hW hR hC hF hst hd hnr

omit [Nominal 𝔸 X] in
theorem sfr_putOut_ne {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {y : X} {p : Part 𝔸 W Fml} :
    ((σ.dropThr t).putOut t y p).out ≠ FMap.empty :=
  proof_sfr_putOut_ne

theorem sfr_tin {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {σ : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml} {σ₁ : Cfg 𝔸 S W Fml Z} {g₁ : Part 𝔸 W Fml}
    {s t : 𝔸} {B N N' : Finset 𝔸}
    (hst : Step M sem σ₁ g₁ s B N v'.2.1) (hsu : Step M sem σ g s B N' u'.2.1)
    (hrel : FRelOf sem E₀ I d u' v') (htB : t ∉ B)
    (hnr : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hns : ∀ κ p, σ₁.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (ht : t ∈ σ.pool.dom) :
    (t ∈ v'.2.1.pool.dom ↔ t ∈ σ₁.pool.dom) ∧ t ∈ u'.2.1.pool.dom :=
  proof_sfr_tin hst hsu hrel htB hnr hns ht

theorem sfr_tc {α β : Type*} {P : α → Prop} {P' : β → Prop} {R : α → β → Prop} {a : α} {b : β}
    {L : List α} {L' : List β} (hab : P' b ↔ P a) (h : List.Forall₂ R L L')
    (hR : ∀ x y, R x y → (P' y ↔ P x)) {X X' : Prop} (hX : X) (hX' : X') :
    (X' ∧ ∀ e ∈ b :: L', ¬ P' e) ↔ (X ∧ ∀ e ∈ a :: L, ¬ P e) :=
  proof_sfr_tc hab h hR hX hX'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem sfRealOk : SFRealOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_sfRealOk

end

end SSA.V7f394f5c.SC.Pool
