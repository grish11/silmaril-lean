module

public import Silmaril.SSA.SpawnLaws.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

/-- Binary choice between return and a silent back edge. -/
noncomputable def chooseAgain (s : M.Sched) : Tree S.R PUnit.{u+1} :=
  open Classical in
  Tree.dagger (fun _ : PUnit.{u+1} => Tree.node s.ch fun b =>
    Tree.ret (if b = s.l then .inl PUnit.unit else .inr PUnit.unit)) PUnit.unit

/-- One choice with the same return on both sides. -/
noncomputable def chooseOnce (s : M.Sched) : Tree S.R PUnit.{u+1} :=
  Tree.node s.ch fun _ => Tree.ret PUnit.unit

end Silmaril.SSA.SpawnLaws
