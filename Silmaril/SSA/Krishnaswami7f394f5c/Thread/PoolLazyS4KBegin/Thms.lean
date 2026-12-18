module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KFirst.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KBegin

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KBegin
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (RStart RoundAt Rounds)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y A A' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem jrel_side {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {a : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {D : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} {q : E.Q} (h : JRel sem E a (D, σ₁, (σ₂, g, q))) :
    σ₂.toTbl = Tbl.nil ∧ BigJoin (σ₂.part (E.part q)) σ₂.slots g :=
  proof_jrel_side h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y A A' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (RStart 𝔸 S W Fml Y A E.Q ×
    (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)))}

theorem rounds_snoc_start (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : FunSupports (↑D₀ : Set 𝔸) c)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
    (hSp : StopOk sem Sp o)
    (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
      ValidRuns M sem Mid Sp D (c x) p)
    (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {e : RStart 𝔸 S W Fml Y A E.Q ×
      (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))}
    (he : e ∈ L) {x' : A} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    ∃ s : RStart 𝔸 S W Fml Y A E.Q,
      Rounds M sem E c F Mid Sp t o D₀ u
        (L ++ [(s, (s.D, Cfg.one s.T t (c s.x) s.p s.o, s.rest))]) ∧
      s.x = x' ∧ s.p = p' ∧ s.D = u.1 ∧ s.o = o ∧
      RoundAt M sem E c F Mid Sp t s u (s.D, Cfg.one s.T t (c s.x) s.p s.o, s.rest) ∧
      (Sum.inr s.x, s.p) ∈ Mid s.D ∧ Supports (↑s.D : Set 𝔸) s.x ∧
      s.rest.1.toTbl = Tbl.nil ∧ BigJoin (s.rest.1.part (E.part s.rest.2.2)) s.rest.1.slots
        s.rest.2.1 :=
  proof_rounds_snoc_start hW hM hE hI hsem hc hFπ hSp hk h he hs

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y A A' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem frel_tok_eq {Z : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml}
    (hs : v.2.1.pool.val t = some (c, p)) : v.2.1.tok.val t = u.2.1.tok.val t :=
  proof_frel_tok_eq h hs

theorem frBeginOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    FrBeginOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_frBeginOk

end

end SSA.V7f394f5c.SC.Pool
