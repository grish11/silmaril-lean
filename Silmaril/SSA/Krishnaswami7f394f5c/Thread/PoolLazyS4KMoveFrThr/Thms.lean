module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrReal.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrThr.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFrReal.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrThr

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrThr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (RStart RoundAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem mft_side {E₀ : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {F₀ : E₀.Q → Prop} {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {acc : Bool} (h : (E₀.resume M sem d F₀).move x B N l acc x') :
    BigJoin (x'.1.part (E₀.part x'.2.2)) x'.1.slots x'.2.1 :=
  proof_mft_side h

theorem mft_rest_val {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {a : 𝔸} {x : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml}
    (ha : v.2.2.1.pool.val a = some x) : u.2.1.pool.val a = some x :=
  proof_mft_rest_val h ha

omit [Nominal 𝔸 Y] in
theorem mft_bstep_mem {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} (h : BStep M sem σ₂ s B N l σ₂') : s ∈ σ₂.pool.dom :=
  proof_mft_bstep_mem h

theorem mft_f2_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' →
      List.Forall₂ (fun a b => R a b ∧ b ∈ L') L L' :=
  proof_mft_f2_mem

theorem mft_here (hW : NomSepAlg.W1 𝔸 W) {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F₀ : E₀.Q → Prop}
    {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {st : RStart 𝔸 S W Fml Y A E₀.Q}
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E₀.Q}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (h : RoundAt M sem E₀ c F₀ Mid Sp t st (D, σ, q) e) (hS : Sound M sem E₀ (D, σ, q))
    (hS' : Sound M sem E₀ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q)) (hz : supp (𝔸 := 𝔸) z.1 ⊆ D)
    (hF : FitsAt sem σ (E₀.part q) z) (hst : Step M sem σ (E₀.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hs : s ∈ e.2.1.pool.dom)
    (hret : ∀ y p, e.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
      RoundAt M sem E₀ c F₀ Mid Sp t st (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q)
        (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', e.2.2) ∧ e.1 = D ∧
      FitsAt sem e.2.1 e.2.2.2.1 z ∧ Step M sem e.2.1 e.2.2.2.1 s B N σ₁' :=
  proof_mft_here hW h hS hS' hz hF hst hd hs hret

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem mfrRdThrOk : MfrRdThrOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfrRdThrOk

end

end SSA.V7f394f5c.SC.Pool
