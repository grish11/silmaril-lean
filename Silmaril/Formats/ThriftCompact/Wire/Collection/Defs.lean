module

public import Silmaril.Formats.ThriftCompact.Traversal.Defs

public section

namespace Silmaril.Formats.ThriftCompact.Wire

/-- A Compact list or set header. The low nibble names the element type.
The high nibble carries counts below 15. Larger counts use an unsigned
varint in the nonnegative i32 range. -/
inductive CollectionHeaderWire (mode : VarintMode) (type : ValueType) : List UInt8 → Nat → Prop where
  | short {byte : UInt8} {count : Nat} (tag : ValueType.ofTag? (byte.toNat % 16) = some type)
      (size : byte.toNat / 16 = count) (small : count < 15) :
      CollectionHeaderWire mode type [byte] count
  | long {byte : UInt8} {lengthBytes : List UInt8} {count : Nat}
      (tag : ValueType.ofTag? (byte.toNat % 16) = some type) (marker : byte.toNat / 16 = 15)
      (length : VarintWire mode lengthBytes count) (width : lengthBytes.length ≤ 5)
      (range : 15 ≤ count ∧ count < 2 ^ 31) :
      CollectionHeaderWire mode type (byte :: lengthBytes) count

/-- Contiguous encodings of homogeneous elements, in wire order. -/
inductive ItemsWire {α : Type} (item : List UInt8 → α → Prop) : List UInt8 → List α → Prop where
  | nil : ItemsWire item [] []
  | cons {bytes rest : List UInt8} {value : α} {values : List α}
      (head : item bytes value) (tail : ItemsWire item rest values) :
      ItemsWire item (bytes ++ rest) (value :: values)

end Silmaril.Formats.ThriftCompact.Wire
