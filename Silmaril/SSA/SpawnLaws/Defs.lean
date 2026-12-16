module

public import Silmaril.SSA.Krishnaswami.Par.ChSpawn.Thms
public import Silmaril.SSA.Krishnaswami.Par.SpawnSeq.Thms

/-!
# Laws for Neel Krishnaswami's two-thread scheduler

Additional results for *ssa-v2*, notes/lab-assertions-par.md.
See [the correspondence](README.md) and the [attribution](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] Machine.instNominalPUnit

/-- A fault of either thread at the current configuration. -/
def AtFault (M : Machine 𝔸 S W) (c : Tree S.R X) (d : Tree S.R Y) (w : W) : Prop :=
  (∃ a κ, c = Tree.node a κ ∧ M.step a w = none) ∨
    (∃ a κ, d = Tree.node a κ ∧ M.step a w = none)

/-- A reachable fault. The optional cutoff excludes configurations at and
after the return of the main (right-hand) thread. -/
def PoolFault (M : Machine 𝔸 S W) (beforeReturn : Bool) (D : Finset 𝔸)
    (c : Tree S.R X) (d : Tree S.R Y) (w : W) : Prop :=
  ∃ c' d' w', M.PReaches D c d w c' d' w' ∧
    (beforeReturn = true → ∀ y, d' ≠ Tree.ret y) ∧ AtFault M c' d' w'

/-- Resume the residual child returned by race and pair the two results. -/
def finish (p : Y × FsTree 𝔸 S X) : Tree S.R (X × Y) :=
  p.2.1.bind fun x => Tree.ret (x, p.1)

/-- Pool freshness checks the current configuration, including the idle
thread. It places no restriction on reuse of names that disappeared. -/
def JointStep (M : Machine 𝔸 S W) (c : Tree S.R X) (d : Tree S.R Y) (w : W)
    (B : Finset 𝔸) (c' : Tree S.R X) (d' : Tree S.R Y) (w' : W) : Prop :=
  M.PStep c d w B c' d' w' ∧ ∃ D, Known D c d w ∧ Disjoint B D

/-- Exit without a globally reserved set or a history of allocated names. -/
inductive JointExit (M : Machine 𝔸 S W) :
    Tree S.R X → Tree S.R Y → W → Finset 𝔸 → X → Y → W → Prop
  | ret (x y w) : JointExit M (Tree.ret x) (Tree.ret y) w ∅ x y w
  | step {c c' d d' w w' w'' B B' x y} :
      JointStep M c d w B c' d' w' → JointExit M c' d' w' B' x y w'' →
      JointExit M c d w (B ∪ B') x y w''

/-- A bottom thread or infinite execution with freshness at each configuration. -/
def JointDiv (M : Machine 𝔸 S W) (c : Tree S.R X) (d : Tree S.R Y) (w : W) : Prop :=
  ∃ I : Tree S.R X → Tree S.R Y → W → Prop, I c d w ∧
    ∀ c d w, I c d w → c = ⊥ ∨ d = ⊥ ∨
      ∃ B c' d' w', JointStep M c d w B c' d' w' ∧ I c' d' w'

end Silmaril.SSA.SpawnLaws
