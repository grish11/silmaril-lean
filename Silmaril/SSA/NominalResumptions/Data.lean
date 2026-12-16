module

public import Silmaril.SSA.NominalResumptions.Polynomial

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- A fixed small space of finite observations. A slot records the input
part and a finite frame sequence. Metadata records faults, divergence and
coverage, including infinite coverage. No field depends on the result type. -/
structure Frames (A : Type) [DecidableEq A] [Infinite A] where
  Part : NomSet A
  Slot : NomSet A
  Meta : NomSet A
  input : Slot → Part
  K : Type
  good : Meta → Prop
  accept : Meta → Slot → Res A Part → Prop
  copy : Slot → Res A Part → Slot → Prop
  fixed : Bool

namespace Frames

variable (D : Frames A) (X : NomSet A)

abbrev Outcome := Res A (X.carrier × D.Part.carrier)
abbrev Event := D.Slot.carrier × D.Outcome X
abbrev Data := D.Meta.carrier × Set (D.Event X)

variable {X} {Y Z : NomSet A}

/-- Forget the returned value under the binder. Only the final part
matters to tests of frame compatibility. -/
def part : D.Outcome X → Res A D.Part :=
  Seg.rmap Prod.snd (fun _ _ => rfl)

def send (f : X ⟶ Y) (e : D.Event X) : D.Event Y :=
  (e.1, mapExit (arrow f) e.2)

def push (f : X ⟶ Y) (s : D.Data X) : D.Data Y :=
  (s.1, D.send f '' s.2)

def exits (s : D.Data X) (p : D.Part) : Set (D.Event X) :=
  {e | e ∈ s.2 ∧ D.input e.1 = p}

/-- Conditions at one naming of the data. A forced copy keeps the
*whole* restricted outcome at the new slot. -/
structure Laws (s : D.Data X) : Prop where
  good : D.good s.1
  bounded (p : D.Part) : Bounded D.K (D.exits s p)
  accept (i : D.Slot) (o : D.Outcome X) : (i, o) ∈ s.2 → D.accept s.1 i (D.part o)
  copy (i j : D.Slot) (o : D.Outcome X) : (i, o) ∈ s.2 → D.copy i (D.part o) j → (j, o) ∈ s.2

/-- Check the conditions at all renamings. With equivariant frame
rules this just checks them at the identity. Fixed families have empty
support. The alternative allows any finite support for the whole family. -/
structure Legal (s : D.Data X) : Prop where
  named : ∃ B : Finset A, Supports (↑B : Set A) s
  fixed : D.fixed = true → ∀ π : FinPerm A, π • s = s
  laws (π : FinPerm A) : D.Laws (π • s)

def Segment (X : NomSet A) := {s : D.Data X // D.Legal s}

end Frames

end Silmaril.SSA.NominalResumptions
