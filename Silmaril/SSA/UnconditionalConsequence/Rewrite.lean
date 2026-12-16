module

public import Silmaril.SSA.UnconditionalConsequence.Scan
public import Silmaril.SSA.CalculiTranslations.Loop
public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction

/-! # Deleting a repeated scan in the original factorial signature -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA _root_.SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

namespace Rescan

/-- Krishnaswami's §3.2 symbols are total maps. Their names impose
no arithmetic laws, in particular no termination requirement. -/
def test {Γ : Ctx signature} (x : Var Γ number) : Tm signature .pure Γ (.sum .unit number) :=
  .case (Tm.pop (S := signature) Instruction.isZero (.var x))
    (.inl (.var .z)) (.inr (Tm.pop (S := signature) Instruction.pred (.var (.s x))))

def scan {Γ : Ctx signature} (x : Var Γ number) : Tm signature .imp Γ .unit :=
  .iter (.var x) (test .z).up

/-- The first variable is the current state and the second is the
initial state. Drop the unit result of the inner scan. -/
def nested : Tm signature .imp [number, number] (.sum .unit number) :=
  .let_ (scan (.s .z)) (test (.s .z)).up

def slow : Tm signature .imp [number] .unit := .iter (.var .z) nested

def fast : Tm signature .imp [number] .unit := scan .z

/-- Open computation equation with no axioms, signature change or
additional parameters. It uses no effectful primitives. -/
def rewrite : Sentence (direct .imp) signature :=
  Equation.native ⟨([number], .unit), slow, fast⟩

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

def transition (a : I.ty number) : PUnit.{u+1} ⊕ I.ty number :=
  Sum.elim Sum.inl (fun _ => Sum.inr (I.pop Instruction.pred a)) (I.pop Instruction.isZero a)

abbrev categorical := ((Freyd.iter.{u,u,u+1} .imp).categoricalIsos (Type u)).room signature

abbrev monadic := ((Freyd.iter.{u,u,u+1} .imp).monadicIsos (Type u)).room signature

theorem sat_iff : categorical.Sat ⟨K, I⟩ rewrite ↔ I.interp slow = I.interp fast :=
  Iff.rfl

end Rescan

end Silmaril.SSA.UnconditionalConsequence
