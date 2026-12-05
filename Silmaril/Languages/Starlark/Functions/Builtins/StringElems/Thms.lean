module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringElems

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem ofStringBytes_observation (bytes : Array UInt8) :
    (Lists.Value.ofStringBytes bytes).stringBytes? = some bytes :=
  Proofs.Languages.Starlark.Functions.Builtins.ofStringBytes_observation bytes

theorem stringElements_iff (bytes : List UInt8) (values : List Lists.Value) :
    StringElements bytes values ↔ bytes.map (fun byte => Lists.Value.ofStringBytes #[byte]) = values :=
  Proofs.Languages.Starlark.Functions.Builtins.stringElements_iff bytes values

/-- The cursor yields the independent one-byte elements of its remaining suffix. -/
theorem stringElemsSuffix_iff (bytes : Array UInt8) (offset : Nat) (values : List Lists.Value) :
    StringElements (bytes.toList.drop offset) values ↔
      (Iteration.Cursor.stringElems bytes offset).collect = values :=
  Proofs.Languages.Starlark.Functions.Builtins.stringElemsSuffix_iff bytes offset values

theorem stringElemsCursor_iff (bytes : Array UInt8) (values : List Lists.Value) :
    StringElements bytes.toList values ↔ stringElemsValues bytes = values :=
  stringElemsSuffix_iff bytes 0 values

theorem stringElements_observe {bytes : List UInt8} {values : List Lists.Value}
    (elements : StringElements bytes values) :
    values.map Lists.Value.stringBytes? = bytes.map (fun byte => some (#[byte] : Array UInt8)) :=
  Proofs.Languages.Starlark.Functions.Builtins.stringElements_observe elements

/-- Language equality and canonical dictionary keys agree on the exact bytes
of any two represented Starlark strings at positive comparison depth. -/
theorem stringEquality_observation (state : State) (depth : Nat) (left right : Lists.Value)
    (lhs rhs : Array UInt8) (observedLeft : left.stringBytes? = some lhs)
    (observedRight : right.stringBytes? = some rhs) :
    Comparison.equalAt state.heap (depth + 1) left right = .ok (decide (lhs = rhs)) ∧
      (state.keyOf left = state.keyOf right ↔ lhs = rhs) :=
  Proofs.Languages.Starlark.Functions.Builtins.stringEquality_observation
    state depth left right lhs rhs observedLeft observedRight

theorem readStringElems_iff (state : State) (bytes : Array UInt8) (index : Lists.Value)
    (out : Outcome Lists.Value) :
    (match normalizeIndex bytes.size index with
      | .error error => out = .error error state
      | .ok offset => ∃ value, StringElement (bytes[offset.val]'(offset.isLt)) value ∧
          out = .ok value state) ↔ readIndex (.stringElems bytes) index state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.readStringElems_iff state bytes index out

/-- Direct indexing of a raw string uses the same byte rule as its view. -/
theorem readRawString_eq_readStringElems (raw : RawString) (index : Lists.Value) :
    readIndex (.rawString raw) index = readIndex (.stringElems raw.bytes) index := by
  cases raw
  rfl

end Silmaril.Languages.Starlark.Functions.Builtins
