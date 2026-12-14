module

import Silmaril.Prelude.Blob.Carriers.Algebra
import Silmaril.Prelude.Blob.Endian.Pattern
import Silmaril.Prelude.SQLite.Defs

/-! Inference with simultaneous byte and SQL interpretations. -/

namespace Silmaril

example (b : ByteArray) : (b : Blob) = Blob.ofBytes b := rfl
example (b : ByteArray) : canon SQLite.Value b = SQLite.Value.blob b := rfl
example : Blob.CoeAgrees KBytes := inferInstance
example : Blob.PreservesMul KWBytes := inferInstance
example : Blob.PreservesOne KLBytes := inferInstance
example : Blob.PreservesAppend (List (Blob.BE UInt32)) := inferInstance
example : Blob.PreservesMul (Blob.ByAppend (List Blob)) := inferInstance
example : Blob.PreservesOne (Blob.ByAppend (Array UInt8)) := inferInstance
example (b : Blob.BE UInt64) : Blob.HasLen b 8 := inferInstance
example : Blob.Pod (Blob.BE UInt16 × Blob.BE UInt64) := inferInstance
example : Blob.Zeroable (Blob.BE UInt32) := inferInstance
example : Blob.bytes (Blob.be (7 : UInt8)) = Blob.bytes (7 : UInt8) := rfl
example : Blob.width (Vector (Blob.BE UInt32) 5) = 20 := rfl
example : Blob.byteLength [Blob.buffer [1, 0], ByteArray.empty, Blob.buffer [42]] = 3 := rfl
example (xs : List Blob) : (xs : Blob) = Blob.concat xs := rfl

example (a b : Blob.ByAppend ByteArray) :
    ((a * b : Blob.ByAppend ByteArray) : Blob) = (a : Blob) * (b : Blob) := Blob.coe_mul a b
example (a b : KBytes) : ((a * b : KBytes) : Blob) = (a : Blob) ++ (b : Blob) := Blob.coe_mul a b
example (a : KBytesN 7) (b : KBytesN 2) : Blob.HasLen (a ++ b) 9 := inferInstance
example : ((1 : KBytes) : Blob) = 1 := Blob.coe_one

-- Noncanonical caches must not affect the algebra or the observed length.
private def raw : KBytes := .node 99 (.leaf 1 0x107) (.leaf 1 0)
example : Blob.byteLength (raw * raw) = 4 := rfl
example : Blob.bytes (raw * raw) = Blob.buffer [7, 0, 7, 0] := by decide +kernel

example (x : UInt8) : (x : Blob) = Blob.ofBytes (Blob.uint8Bytes x) := rfl
example (x : UInt16) : (x : Blob) = Blob.ofBytes (Blob.uint16Bytes x) := rfl
example (x : UInt32) : (x : Blob) = Blob.ofBytes (Blob.uint32Bytes x) := rfl
example (x : UInt64) : (x : Blob) = Blob.ofBytes (Blob.uint64Bytes x) := rfl

example : Blob.bytes [Blob.be (0x0102 : UInt16), Blob.be (0x0304 : UInt16)] =
    Blob.buffer [1, 2, 3, 4] := by decide +kernel
example : Blob.bytes (Blob.be (0x0102030405060700 : UInt64)) =
    Blob.buffer [1, 2, 3, 4, 5, 6, 7, 0] := by decide +kernel

-- A carry across a byte boundary reverses the little-endian lexical comparison.
example : Blob.bytes (256 : UInt16) < Blob.bytes (255 : UInt16) := by
  rw [← ByteArray.data_lt_data, ← Array.lt_toList]
  exact List.cons_lt_cons_of_lt (by decide : (0 : UInt8) < 255)
example : Blob.bytes (Blob.be (255 : UInt16)) < Blob.bytes (Blob.be (256 : UInt16)) :=
  (Blob.bytes_be_lt _ _).mpr (by decide)
example (x y : UInt64) : (Blob.be x : Blob) < (Blob.be y : Blob) ↔ x < y := Blob.coe_be_lt x y
example : (2 : UInt32) * 3 = 6 := by decide
example : True := by
  fail_if_success have : Blob.PreservesMul UInt32 := inferInstance
  fail_if_success have : Blob.PreservesOne UInt8 := inferInstance
  trivial

end Silmaril
