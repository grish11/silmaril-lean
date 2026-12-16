module

public import Silmaril.SSA.SpawnLaws.Multiple.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

/-- Action and return bounds on every finite path of a tree. This strengthens
`Acts` with information about the leaf, without imposing termination. -/
def Bounds {R : ActSig.{u}} {X : Type u} (A : R.Act → Prop) (Q : X → Prop)
    (c : Tree R.R X) : Prop :=
  ∃ J : Tree R.R X → Prop, J c ∧
    (∀ x, J (Tree.ret x) → Q x) ∧
    ∀ a κ, J (_root_.SSA.Tree.node a κ) → A a ∧ ∀ r, J (κ r)

/-- The action bound of §10.12, including scheduler choices. -/
def LocalChoice (I : Model 𝔸 S W) (a : I.sig.Act) : Prop :=
  GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch

/-- Every lifted thread is inhale-free. Spawning is allowed at every boundary. -/
def LocalThreads : {Γ : Ctx S} → {l : S.LTy} → STm I Γ l → Prop
  | _, _, .lift r => NoInhale r ∧ r.Thr
  | _, _, .spawn a b | _, _, .seq a b | _, _, .case _ a b => LocalThreads a ∧ LocalThreads b
  | _, _, .par a b k => LocalThreads a ∧ LocalThreads b ∧ LocalThreads k
  | _, _, .iter _ a => LocalThreads a

end Silmaril.SSA.SpawnLaws
