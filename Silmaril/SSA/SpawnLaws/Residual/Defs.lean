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

/-- The child is safe in every frame and its only possible exit leaves
exactly the frame. It need not exit. -/
def Drains (I : Model 𝔸 S W) (t : I.Th) (h : W) : Prop :=
  ∀ f w, Join h f w → ¬ I.M.Faults t.1 w ∧
    ∀ o, I.M.ExitsTo t.1 w o → o = Res.mk ∅ (PUnit.unit, f)

/-- Open postcondition. The main exit owns one part and the residual
owns the other. Locality of the residual survives fresh renaming. -/
def residualPost (I : Model 𝔸 S W) {X : Type} (Q : Set (X × W)) : Set ((X × I.Th) × W) :=
  {p | ∃ h r, Join h r p.2 ∧ (p.1.1, h) ∈ Q ∧ Drains I p.1.2 r ∧
    ∀ π : FinPerm 𝔸, Acts (LocalChoice I) (π • p.1.2.1)}

/-- Only loop bodies must have a negative spawn effect. Other regions
may pass live threads through any number of joins and sequences. -/
def JoinedLoops : {Γ : Ctx S} → {l : S.LTy} → STm I Γ l → Prop
  | _, _, .lift _ => True
  | _, _, .spawn a b | _, _, .seq a b | _, _, .case _ a b => JoinedLoops a ∧ JoinedLoops b
  | _, _, .par a b k => JoinedLoops a ∧ JoinedLoops b ∧ JoinedLoops k
  | _, _, .iter _ a => maySpawn a = false

end Silmaril.SSA.SpawnLaws
