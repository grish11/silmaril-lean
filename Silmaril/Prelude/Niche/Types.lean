module

public import Silmaril.Prelude.CLayout.Defs

/-! # Scalar restrictions and their C storage types -/

@[expose] public section
namespace Silmaril

universe u
variable {T : Type u}

/-- Restrict the values without changing their bytes. -/
structure Restricted (T : Type u) (accept : T → Prop) where
  value : T
  allowed : accept value
  deriving DecidableEq, Repr

namespace Restricted

variable {accept : T → Prop}

@[ext] theorem ext {x y : Restricted T accept} (h : x.value = y.value) : x = y := by
  cases x; cases y; cases h; rfl

def of? [DecidablePred accept] (x : T) : Option (Restricted T accept) :=
  if h : accept x then some ⟨x, h⟩ else none

instance {T : Type} {p : T → Prop} [CLayout.HasType T] : CLayout.HasType (Restricted T p) :=
  ⟨CLayout.HasType.ty T⟩

end Restricted

/-- Only a distinguished zero is required to form the type. -/
abbrev NonZero (T : Type u) [Zero T] := Restricted T (· ≠ 0)

/-- Endpoints of the numeric range, in the carrier's signed or unsigned interpretation. -/
class IntegerBounds (T : Type u) where
  lower : T
  upper : T
  distinct : lower ≠ upper
  between : ∃ x, x ≠ lower ∧ x ≠ upper

abbrev Interior (T : Type u) [b : IntegerBounds T] :=
  Restricted T (fun x => x ≠ b.lower ∧ x ≠ b.upper)

class Null (T : Type u) where
  null : T

abbrev NonNull (T : Type u) [Null T] := Restricted T (· ≠ Null.null)

instance : IntegerBounds UInt8 := ⟨0, -1, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds Int8 := ⟨Int8.minValue, Int8.maxValue, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds UInt16 := ⟨0, -1, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds Int16 := ⟨Int16.minValue, Int16.maxValue, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds UInt32 := ⟨0, -1, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds Int32 := ⟨Int32.minValue, Int32.maxValue, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds UInt64 := ⟨0, -1, by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds Int64 := ⟨Int64.minValue, Int64.maxValue, by decide, ⟨1, by decide⟩⟩

/-- Lean/Rust scalar geometry uses the UInt32 leaf, distinct from C plain char. -/
instance : CLayout.HasType Char := ⟨CLayout.HasType.ty UInt32⟩

end Silmaril
