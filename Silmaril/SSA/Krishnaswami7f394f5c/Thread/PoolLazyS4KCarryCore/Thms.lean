module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryCore

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryCore
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']
  [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem scc_join_cell (π : FinPerm 𝔸) {ℓ : 𝔸} {cl : LCell Fml} {x y : Part 𝔸 W Fml}
    (h : Join x (cell W ℓ cl) y) : Join (π • x) (cell W (π ℓ) (π • cl)) (π • y) :=
  proof_scc_join_cell π h

theorem scc_acquire (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {m : 𝔸}
    {q : Part 𝔸 W Fml} (hm : Move sem σ g (.node (.acquire m q)) σ' g')
    (σl : Cfg 𝔸 S W Fml X')
    (hl : ∀ R : Fml, σ.lk.val m = some (R, .free q) →
      σl.lk.val (π m) = some (π • R, .free (π • q))) :
    (∃ R : Fml, σ.lk.val m = some (R, .free q)) ∧
    ∃ (σl' : Cfg 𝔸 S W Fml X') (gl' : Part 𝔸 W Fml),
      Move sem σl (π • g) (.node (.acquire (π m) (π • q))) σl' gl' :=
  proof_scc_acquire π hm σl hl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']
  [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem s4CarryCoreOk (hL : S4LibShownOk (Y := Y) M sem own)
    (hC : S4CarryChainOk (Y := Y) M sem own) (hS : S4TakeSideOk S sem) :
    S4CarryCoreOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4CarryCoreOk hL hC hS

end

end SSA.V7f394f5c.SC.Pool
