module

import Silmaril.Prelude.CEnum.Derive

/-! Reject invalid tables before integer conversion. Roll back late conflicts too. -/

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
