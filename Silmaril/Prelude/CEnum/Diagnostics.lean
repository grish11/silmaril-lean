module

public import Silmaril.Prelude.CEnum.Thms
import Silmaril.Prelude.CEnum.Derive

/-! Check private consumers, table validation and rollback on conflicts. -/

open Silmaril

inductive Pair where | a | b

/-- error: duplicate enum code 16 -/
#guard_msgs in
attribute [c_enum UInt16 (a = 16, b = 0x10)] Pair

/-- error: duplicate constructor 'a' -/
#guard_msgs in
attribute [c_enum UInt16 (a = 0, a = 1)] Pair

/-- error: missing code for 'b' -/
#guard_msgs in
attribute [c_enum UInt16 (a = 0)] Pair

/-- error: unknown constructor 'c' -/
#guard_msgs in
attribute [c_enum UInt16 (a = 0, c = 1)] Pair

/-- error: code 256 out of range for UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (a = 0, b = 256)] Pair

/-- error: code -1 out of range for UInt32 -/
#guard_msgs in
attribute [c_enum UInt32 (a = 0, b = -1)] Pair

/-- error: code -129 out of range for Int8 -/
#guard_msgs in
attribute [c_enum Int8 (a = -129, b = 0)] Pair

/-- error: code 32768 out of range for Int16 -/
#guard_msgs in
attribute [c_enum Int16 (a = 0, b = 32768)] Pair

/-- error: expected Int8/16/32/64 or UInt8/16/32/64 -/
#guard_msgs in
attribute [c_enum Float (a = 0, b = 1)] Pair

/-- error: flag 0 must have exactly one set bit -/
#guard_msgs in
attribute [c_enum UInt8 (a = 0, b = 1) flags] Pair

/-- error: flag 3 must have exactly one set bit -/
#guard_msgs in
attribute [c_enum UInt8 (a = 1, b = 3) flags] Pair

instance : CLayout.HasType Pair := ⟨.leaf .short⟩

/-- error: already has an instance of CLayout.HasType Pair -/
#guard_msgs in
attribute [c_enum UInt8 (a = 0, b = 1)] Pair

#check_failure Pair.instCEnum
#check_failure Pair.instCoeCode
example : CLayout.HasType.ty Pair = .leaf .short := rfl

/-- error: expected a nonempty, non-indexed, single inductive type -/
#guard_msgs in
@[c_enum UInt8 (zero = 0)]
inductive Indexed : Nat → Type where | zero : Indexed 0

/-- error: expected an inductive in Type -/
#guard_msgs in
@[c_enum UInt8 (yes = 1)]
inductive Fact : Prop where | yes

-- Private tag equality must compile with the same argument types in both
-- the local and exported compiler environments.
@[c_enum UInt8 (a = 1, b = 2)]
private inductive Hidden where | a (x : Nat) | b

@[c_enum UInt8 (a = 1, b = 2)]
inductive Implicit where | a (x : Nat) | b

def sameHidden (x y : Hidden.Tag) : Bool := decide (x = y)
def sameImplicit (x y : Implicit.Tag) : Bool := decide (x = y)

example : sameHidden Hidden.Tag.a Hidden.Tag.a = true := by decide
example : sameImplicit Implicit.Tag.a Implicit.Tag.b = false := by decide
example : Hidden.Tag.a ≠ Hidden.Tag.b := by decide
example : Implicit.Tag.a ≠ Implicit.Tag.b := by decide
example (x : Hidden) : (x : UInt8) = CEnum.flatten x := rfl
example : CEnum.decode (T := Implicit) (1 : UInt8) = some Implicit.Tag.a := by decide

inductive Existing where | first | second

section
local instance : CoeTC Existing UInt8 := ⟨fun _ => 99⟩
/-- error: existing coercion from Existing to UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
end

section
local instance : CoeDep Existing Existing.first UInt8 := ⟨99⟩
/-- error: existing dependent coercion from Existing to UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
end

section
local instance : Coe Existing UInt8 := ⟨fun _ => 99⟩
/-- error: existing coercion from Existing to UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
end

-- The local casts are gone and all rejected derivations rolled back.
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
example : (Existing.first : UInt8) = CEnum.flatten Existing.first := rfl

public inductive Legacy where | a (x : Nat) | b

section
local instance : Coe Legacy UInt16 := ⟨fun _ => 99⟩
/-- error: existing coercion from Legacy to UInt16 -/
#guard_msgs in
attribute [c_enum UInt16 (a = 1, b = 2)] Legacy
end

section
local instance : CoeDep Legacy (Legacy.a 42) UInt16 := ⟨99⟩
/-- error: existing dependent coercion from Legacy to UInt16 -/
#guard_msgs in
attribute [c_enum UInt16 (a = 1, b = 2)] Legacy
end

#check_failure Legacy.Tag
#check_failure Legacy.instCEnum
