module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHyp.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KNoStop

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KNoStop
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem estep_q {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part a b) : b.2.2 = a.2.2 :=
  proof_estep_q h

theorem frel_rest_thr {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {s : 𝔸} {e : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml}
    (he : v.2.2.1.pool.val s = some e) : u.2.1.pool.val s = some e :=
  proof_frel_rest_thr h he

theorem frel_pool_thr {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {s : 𝔸} {c₀ : Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} (he : v.2.1.pool.val s = some (c₀, p)) :
    u.2.1.pool.val s = some (Tree.bind c₀ d, p) :=
  proof_frel_pool_thr h he

theorem dagger_stop {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {x : A}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    (h : Tree.dagger c x = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (x'' : A) (κ₀ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)),
      Tree.Silent c x x'' ∧ c x'' = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ₀ :=
  proof_dagger_stop h

theorem noStop_silent {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (H : UnifHypR M sem J J' sd c c' τ)
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Y} {q : E₀.Q} {t : 𝔸} (hsd : sd ⊆ D) (hK : Known E₀ D σ q)
    (hG : Sound M sem E₀ (D, σ, q)) {x x'' : A} (hsil : Tree.Silent c x x'')
    {κ₀ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (hc : c x'' = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ₀) :
    ∀ {p : Part 𝔸 W Fml}, σ.pool.val t = some (Tree.dagger c x, p) →
      Supports (↑D : Set 𝔸) x → (x, p) ∈ J D → False :=
  proof_noStop_silent H hsd hK hG hsil hc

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

theorem s4LoopNoStopOk : S4LoopNoStopOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4LoopNoStopOk

end

end SSA.V7f394f5c.SC.Pool
