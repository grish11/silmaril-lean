module

public import Silmaril.SSA.SpawnLaws.Loops.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

attribute [local instance] Machine.instNominalPUnit

/-- At each reachable exit under a compatible frame, the returned thread
is the return leaf. This imposes no condition on unreachable leaves. -/
def FinishedExits (M : Machine 𝔸 S W) (c : Tree S.R (X × Th 𝔸 S)) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, Join h g w → ∀ B p w', M.Exits c w B p w' → p.2.1 = Tree.ret PUnit.unit

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Start a loop that keeps spawning empty children, then return immediately. -/
def escapeLoop (I : Model 𝔸 S W) (Γ : Ctx S) : STm I Γ (.arr .unit) :=
  .spawn (spawnForever (.lift (.exit .unit))) (.lift (.exit .unit))

end Silmaril.SSA.SpawnLaws
