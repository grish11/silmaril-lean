module

import Silmaril.Prelude.CUnion.Derive

/-! Malformed declarations must leave no partial union API. -/

inductive Msg where
  | x (v : UInt8)
  | y (v : UInt32)

/-- error: duplicate tag 7 -/
#guard_msgs in
attribute [c_union tagged UInt8 [7,7]] Msg

#check_failure Msg.variant
#check_failure Msg.payload

/-- error: tag 256 out of range for UInt8 -/
#guard_msgs in
attribute [c_union tagged UInt8 [0,256]] Msg

/-- error: tag -129 out of range for Int8 -/
#guard_msgs in
attribute [c_union tagged Int8 [-129,0]] Msg

/-- error: expected 2 tag values in constructor order -/
#guard_msgs in
attribute [c_union tagged Int16 [1]] Msg

/-- error: missing tag for 'x' -/
#guard_msgs in
attribute [c_union tagged UInt8 (y = 2)] Msg

/-- error: expected an 8, 16, 32 or 64 bit signed or unsigned integer tag -/
#guard_msgs in
attribute [c_union tagged Float [1,2]] Msg

/-- error: 'Bad.bad' requires CLayout.HasType Nat -/
#guard_msgs in
@[c_union] inductive Bad where
  | bad (x : Nat)

/-- error: c_union requires a nonempty, nonrecursive, monomorphic inductive in Type -/
#guard_msgs in
@[c_union] inductive Recursive where
  | done
  | more (r : Recursive)

/-- error: 'Dep.mk' requires independent data fields in Type -/
#guard_msgs in
@[c_union] inductive Dep where
  | mk (x : UInt8) (y : Fin x.toNat)
