module

public import Silmaril.Prelude.Image.Defs

/-! # Reads through a relation between values -/

@[expose] public section

namespace Silmaril

universe u v w x
variable {V : Type v} {W : Type w} {S : Type u} {T : Type x}

/-- An arbitrary relation. Definedness and uniqueness are checked per input. -/
abbrev ReadRange (V : Type v) (W : Type w) := V → W → Prop

/-- The range at `v` is the singleton `w`. -/
def ReadRange.At (R : ReadRange V W) (v : V) (w : W) : Prop :=
  R v w ∧ ∀ w', R v w' → w' = w

def ReadRange.ofPartial (f : V → Option W) : ReadRange V W := fun v w => f v = some w

/-- The output carrier and the range at this input denote the same singleton. -/
def ReadAt [Image W T] (R : ReadRange V W) (v : V) (b : T) : Prop :=
  ∃ w, R.At v w ∧ CanonImage b w

variable [Image V S] [Image W T]

/-- Some possible input gives the specified output. -/
def Read (R : ReadRange V W) (a : S) (b : T) : Prop :=
  ∃ v, IsImage a v ∧ ReadAt R v b

/-- Every possible input gives this output. Vacuous even for an invalid output
when there is no input image. -/
def ReadAll (R : ReadRange V W) (a : S) (b : T) : Prop :=
  ∀ v, IsImage a v → ReadAt R v b

def ReadBoth (R : ReadRange V W) (a : S) (b : T) : Prop :=
  ReadAll R a b ∧ HasImage V a

end Silmaril
