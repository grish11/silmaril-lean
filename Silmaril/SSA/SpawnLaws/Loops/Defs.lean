module

public import Silmaril.SSA.SpawnLaws.Residual.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Run at most `n` rounds, replacing unfinished tails by bottom. -/
def unroll (c : X → Tree S.R (Z ⊕ X)) : ℕ → X → Tree S.R Z
  | 0, _ => ⊥
  | n + 1, x => (c x).bind (Sum.elim Tree.ret (unroll c n))

/-- Change the loop state at a back edge and preserve final results. -/
def backMap (f : X → Tree S.R Y) : Z ⊕ X → Tree S.R (Z ⊕ Y) :=
  Sum.elim (fun z => Tree.ret (.inl z)) (fun x => (f x).bind fun y => Tree.ret (.inr y))

/-- An effectful change of loop state. Its commuting square compares
one round, in every frame. If the change of state cannot diverge, it
must exit at one outcome without private names. Neither loop needs to
terminate. The single support can be enlarged by finite union. -/
structure LoopMap (M : Machine 𝔸 S W) (D : Finset 𝔸) (c : X → Tree S.R (Z ⊕ X))
    (d : Y → Tree S.R (Z ⊕ Y)) (f : X → Tree S.R Y)
    (I : Set (X × W)) (J : Set (Y × W)) (Q : Set (Z × W)) : Prop where
  sc : FunSupports (↑D : Set 𝔸) c
  sd : FunSupports (↑D : Set 𝔸) d
  sf : FunSupports (↑D : Set 𝔸) f
  si : Supports (↑D : Set 𝔸) I
  sj : Supports (↑D : Set 𝔸) J
  sq : Supports (↑D : Set 𝔸) Q
  tc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)
  td : ∀ y, M.Triple (d y) {h | (y, h) ∈ J} (sumPost Q J)
  tf : ∀ x, M.Triple (f x) {h | (x, h) ∈ I} J
  step : ∀ x, M.Agree ((c x).bind (backMap f)) ((f x).bind d) {h | (x, h) ∈ I}
  unique : ∀ x h, (x, h) ∈ I → ∀ g w, Join h g w → ¬ M.Diverges (f x) w →
    ∃ y v, M.ExitsTo (f x) w (Res.mk ∅ (y, v)) ∧
      ∀ o, M.ExitsTo (f x) w o → o = Res.mk ∅ (y, v)

end Silmaril.SSA.SpawnLaws
