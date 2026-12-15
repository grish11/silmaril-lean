module

public import Silmaril.Prelude.Layout.Defs

/-! # Storage requirements over a vocabulary of type IDs -/

@[expose] public section
namespace Silmaril.Layout

/-- As a storage requirement, `actual` supplies at least the requested capacity
and guarantees every requested address constraint. This says nothing about
interchangeability of values, field positions or array strides. -/
def Refines (actual required : Layout) : Prop :=
  required.size ≤ actual.size ∧ required.align ∣ actual.align

instance (actual required : Layout) : Decidable (Refines actual required) :=
  inferInstanceAs (Decidable (required.size ≤ actual.size ∧ required.align ∣ actual.align))

/-- A region starts at an admissible offset and has sufficient capacity. -/
def Fits (l : Layout) (start capacity : Nat) : Prop :=
  l.align ∣ start ∧ l.size ≤ capacity

namespace Institution

universe u v
variable {ι : Type u} {κ : Type v}

/-- A partial ABI table interprets the IDs in a signature. -/
abbrev Model (ι : Type u) := ι → Result

structure Sentence (ι : Type u) where
  id : ι
  required : Layout

def Sentence.map (f : ι → κ) (s : Sentence ι) : Sentence κ := ⟨f s.id, s.required⟩

def reduct (f : ι → κ) (m : Model κ) : Model ι := m ∘ f

/-- Opaque and missing IDs satisfy no positive storage requirement. -/
def Satisfies (m : Model ι) (s : Sentence ι) : Prop :=
  match m s.id with
  | .ok l => Refines l s.required
  | .error _ => False

instance (m : Model ι) (s : Sentence ι) : Decidable (Satisfies m s) :=
  match h : m s.id with
  | .ok l => decidable_of_iff (Refines l s.required) (by simp [Satisfies, h])
  | .error _ => isFalse (by simp [Satisfies, h])

end Institution
end Silmaril.Layout
