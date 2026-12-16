module

public import Silmaril.SSA.SpawnLaws.Image.Thms
public import Silmaril.SSA.SpawnLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms

/-! # Spawn and the decorated fork calculus of Neel Krishnaswami -/

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Fml : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

attribute [local instance] Machine.instNominalPUnit

/-- The parent receives a fresh handle and detaches it immediately. -/
noncomputable def detached (P Q : Fml) (c r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  _root_.SSA.Tree.node ⟨.inr .fork, (P, Q)⟩ fun b =>
    Sum.elim (fun a => _root_.SSA.Tree.node ⟨.inr .detach, a⟩ fun _ => r) (fun _ => c) b

/-- A precise annotation that transfers exactly the given memory part and no tokens. -/
def exactPart (v : W) : Set (Part 𝔸 W W) := {(v, emp)}

/-- Lower one spawn boundary. The thread runs its own tree and stops.
The parent has the original return type. -/
noncomputable def forkSpawn (h : W) (c : Tree S.R PUnit.{u+1}) (r : Tree S.R X) :
    Tree (thrSigF 𝔸 W S).R X :=
  detached h emp ((Tree.thrF c).bind fun _ => stopTree 𝔸 W S X) (Tree.thrF r)

end Silmaril.SSA.SpawnLaws
