module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-!
# Neel Krishnaswami's primitive and region exchange

New conditions on the pinned runs of *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Finitely many nominal outcomes of each primitive reached from this input.
Different representatives of a private name count only once. -/
def FiniteAt (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) : Prop :=
  ∀ a f v O, M.Reaches c w (Tree.node a f) v → M.step a v = some O → O.Finite

/-- Run both prefixes in this order and combine their results. -/
noncomputable def order (c : Tree S.R X) (d : Tree S.R Y) (f : X → Y → Z) : Tree S.R Z :=
  c.bind fun x => d.bind fun y => Tree.ret (f x y)

/-- The result-retaining instance of the primitive equation (I3) at one state.
The action arguments are fixed before either action runs. -/
def Square (M : Machine 𝔸 S W) (a b : S.Act) (w : W) : Prop :=
  M.out (Machine.two a b Prod.mk) w = M.out (Machine.two b a (fun y x => (x,y))) w

/-- An invariant on residual prefixes and the whole state. The conditions concern
single steps only. Bound names may always be chosen off the finite set D. -/
structure Guard (M : Machine 𝔸 S W) (R : Tree S.R X → Tree S.R Y → W → Prop) : Prop where
  next : ∀ c d w, R c d w → ∃ D : Finset 𝔸,
    Supports (↑D : Set 𝔸) c ∧ Supports (↑D : Set 𝔸) d ∧
    (∀ B u v, M.Step c w B u v → Disjoint B D → R u d v) ∧
    (∀ B u v, M.Step d w B u v → Disjoint B D → R c u v)
  left : ∀ a f d w, R (Tree.node a f) d w → ∃ O, M.step a w = some O ∧ O.Nonempty
  right : ∀ c b g w, R c (Tree.node b g) w → ∃ O, M.step b w = some O ∧ O.Nonempty
  square : ∀ a f b g w, R (Tree.node a f) (Tree.node b g) w → Square M a b w

end SSA.FiniteExchange
