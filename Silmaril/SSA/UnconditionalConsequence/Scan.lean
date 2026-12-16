module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-! # Two pure-control loops with the same transitions and different work -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA
universe u
variable {D A B : Type u}

namespace Scan

variable (K : IndexedElgotFreyd.{u} (Type u)) (start : D → A) (δ : A → B ⊕ A)

/-- Initialize the loop state and retain the input as a parameter. -/
def init : D ⟶ D × A := ↾fun d => (d, start d)

def body : K.Hom (D × A) (B ⊕ A) := K.pure (↾fun p => δ p.2)

/-- Follow δ to the first left tag. -/
def once : K.Hom D B := K.reidx (init start) (K.iter (body K δ))

/-- Before every test, including the final one, run the same scan
from the original start and discard its result. -/
def repeatedBody : K.Hom (D × A) (B ⊕ A) :=
  K.bind (K.reidx (↾Prod.fst) (once K start δ)) (K.pure (↾fun p => δ p.1.2))

def repeated : K.Hom D B := K.reidx (init start) (K.iter (repeatedBody K start δ))

/-- Pull a whole computation back to one input. -/
def point (d : D) (f : K.Hom D B) : K.Hom PUnit.{u+1} B := K.reidx (↾fun _ => d) f

/-- A finite exit, in Krishnaswami’s relation semantics. -/
def Exits (a : A) (b : B) : Prop :=
  TypeModel.Rel.Run (TypeModel.Rel.pure fun p : PUnit.{u+1} × A => δ p.2) .unit a b

end Scan

end Silmaril.SSA.UnconditionalConsequence
