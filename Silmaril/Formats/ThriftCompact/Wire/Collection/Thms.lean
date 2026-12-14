module

public import Silmaril.Formats.ThriftCompact.Wire.Collection.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Defs
import Silmaril.Proofs.Formats.ThriftCompact.Wire.Collection

public section

namespace Silmaril.Formats.ThriftCompact.Wire

/-- Embed homogeneous element witnesses into a shared value type without
changing their bytes. -/
theorem ItemsWire.map {α β : Type} {item : List UInt8 → β → Prop} {bytes : List UInt8}
    {xs : List α} (f : α → β) (wire : ItemsWire (fun bs x => item bs (f x)) bytes xs) :
    ItemsWire item bytes (xs.map f) := by
  induction wire with
  | nil => exact .nil
  | cons head _ ih => exact .cons head ih

/-- A header is nonempty, so the prefix equality bounds even an empty
collection and fixes the precise remainder of the source. -/
theorem CollectionHeaderWire.extent {mode : VarintMode} {type : ValueType} {count offset : Nat} {source : Bytes}
    {header payload suffix : List UInt8} (wire : CollectionHeaderWire mode type header count)
    (at_ : source.toList.drop offset = header ++ payload ++ suffix) :
    offset + header.length + payload.length ≤ source.length ∧
      source.toList.drop (offset + header.length + payload.length) = suffix :=
  Proofs.Formats.ThriftCompact.Wire.Collection.extent wire at_

/-- Both Compact header forms recover the type and count in the selected
varint mode. The next cursor is the first byte of the payload. -/
theorem readCollectionHeader_wire {mode : VarintMode} {type : ValueType} {header suffix : List UInt8}
    {count limit offset : Nat} {source : Bytes}
    (wire : CollectionHeaderWire mode type header count) (fits : count ≤ limit)
    (at_ : source.toList.drop offset = header ++ suffix) :
    readCollectionHeader mode limit source offset = .ok (⟨count, type⟩, offset + header.length) :=
  Proofs.Formats.ThriftCompact.Wire.Collection.readCollectionHeader_wire wire fits at_

open Traversal

variable {α ε : Type} {reader : Reader} {fail : Traversal.Error → ε}
  {read : Nat → Except ε (α × Nat)} {item : List UInt8 → α → Prop}
  {type : ValueType} {offset : Nat} {header payload suffix : List UInt8} {values : List α}

/-- Structural traversal of a homogeneous list consumes the header and all
elements. One level is reserved for the list. Each element fits the remaining
depth and has the declared payload type, excluding inline field booleans. -/
theorem skipList_wire {depth : Nat} {xs : List Value}
    (wire : CollectionHeaderWire reader.mode type header xs.length)
    (items : ItemsWire (PayloadWire reader.mode) payload xs)
    (count : xs.length ≤ reader.limits.maxCollectionSize)
    (elements : ∀ v ∈ xs, v.fieldType = .payload type ∧ Value.Fits reader.limits depth v)
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    skipField reader (depth + 1) (.payload .list) offset =
      .ok ((), offset + header.length + payload.length) :=
  Proofs.Formats.ThriftCompact.Wire.Collection.skipList_wire wire items count elements at_

/-- Lift a uniform element decoding law to an entire typed list. Elements
are read contiguously in wire order, with no list success premise. -/
theorem readList_wire (wire : CollectionHeaderWire reader.mode type header values.length)
    (items : ItemsWire item payload values) (fits : values.length ≤ reader.limits.maxCollectionSize)
    (decode : ∀ {bytes value start rest}, item bytes value → reader.source.toList.drop start = bytes ++ rest →
      read start = .ok (value, start + bytes.length))
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    readList reader fail type read offset = .ok (values, offset + header.length + payload.length) :=
  Proofs.Formats.ThriftCompact.Wire.Collection.readList_wire wire items fits decode at_

/-- The signed i32 element law discharges the callback premise for the
integer reader used by Parquet footer encoding lists. -/
theorem readList_i32_wire {ints : List Int}
    (wire : CollectionHeaderWire reader.mode .i32 header ints.length)
    (items : ItemsWire (fun bytes n => PayloadWire reader.mode bytes (.int .i32 n)) payload ints)
    (fits : ints.length ≤ reader.limits.maxCollectionSize)
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    readList reader fail .i32 (fun i =>
      ((readSigned .i32 reader.mode reader.source i).mapError Traversal.Error.compact).mapError fail) offset =
      .ok (ints, offset + header.length + payload.length) :=
  Proofs.Formats.ThriftCompact.Wire.Collection.readList_i32_wire wire items fits at_

end Silmaril.Formats.ThriftCompact.Wire
