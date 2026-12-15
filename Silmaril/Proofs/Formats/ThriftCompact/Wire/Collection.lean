module

public import Silmaril.Formats.ThriftCompact.Wire.Collection.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Defs
import Silmaril.Formats.ThriftCompact.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.ThriftCompact.Wire.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

public section

namespace Silmaril.Proofs.Formats.ThriftCompact.Wire.Collection

open Silmaril.Formats ThriftCompact ThriftCompact.Wire

theorem extent {mode : VarintMode} {type : ValueType} {count offset : Nat} {source : Bytes}
    {header payload suffix : List UInt8} (wire : CollectionHeaderWire mode type header count)
    (at_ : source.toList.drop offset = header ++ payload ++ suffix) :
    offset + header.length + payload.length ≤ source.length ∧
      source.toList.drop (offset + header.length + payload.length) = suffix := by
  have positive : 0 < header.length := by cases wire <;> simp
  have len := congrArg List.length at_
  simp only [List.length_drop, Bytes.length_toList, List.length_append] at len
  refine ⟨by omega, ?_⟩
  rw [Nat.add_assoc, ← List.length_append, ← List.drop_drop, at_, List.drop_left]

private theorem octet {source : Bytes} {offset : Nat} {byte : UInt8} {tail : List UInt8}
    (h : source.toList.drop offset = byte :: tail) :
    readOctet source offset = .ok (byte, offset + 1) := by
  have atByte : source.data[offset]? = some byte := by
    change source.data.data[offset]? = some byte
    simpa [Bytes.toList] using congrArg List.head? h
  simp [readOctet, atByte]

theorem readCollectionHeader_wire {mode : VarintMode} {type : ValueType} {header suffix : List UInt8}
    {count limit offset : Nat} {source : Bytes}
    (wire : CollectionHeaderWire mode type header count) (fits : count ≤ limit)
    (at_ : source.toList.drop offset = header ++ suffix) :
    readCollectionHeader mode limit source offset = .ok (⟨count, type⟩, offset + header.length) := by
  cases wire with
  | short tag size small =>
    have ne : count ≠ 15 := by omega
    simp [readCollectionHeader, octet at_, tag, size, ne, Nat.not_lt.mpr fits, bind, Except.bind, pure, Except.pure]
  | @long byte bytes _ tag marker varint width range =>
    have rest : source.toList.drop (offset + 1) = bytes ++ suffix := by
      rw [← List.drop_drop, at_]
      rfl
    have len : readVarint .i32 mode source (offset + 1) = .ok (count, offset + 1 + bytes.length) :=
      readVarint_ok_iff.mpr ⟨by simp [Width.bits]; omega, bytes, suffix, rest, varint, width, rfl⟩
    simp [readCollectionHeader, octet at_, tag, marker, readLength, len, range.2, fits, Nat.not_lt.mpr range.1,
      bind, Except.bind, pure, Except.pure]
    omega

open Traversal

variable {α ε : Type} {reader : Reader} {fail : Traversal.Error → ε}
  {read : Nat → Except ε (α × Nat)} {item : List UInt8 → α → Prop}
  {type : ValueType} {offset : Nat} {header payload suffix : List UInt8} {values : List α}

private theorem skip_items {depth : Nat} {xs : List Value}
    (items : ItemsWire (PayloadWire reader.mode) payload xs)
    (elements : ∀ v ∈ xs, v.fieldType = .payload type ∧ Value.Fits reader.limits depth v)
    (at_ : reader.source.toList.drop offset = payload ++ suffix) :
    skipMany (skipValue reader depth type) xs.length offset = .ok ((), offset + payload.length) := by
  induction items generalizing offset with
  | nil => simp [skipMany]
  | @cons bytes rest v xs head tail ih =>
    rw [List.append_assoc] at at_
    obtain ⟨tag, fits⟩ := elements v (by simp)
    have step := skipField_wire head fits at_
    rw [tag] at step
    change skipValue reader depth type offset = _ at step
    have next : reader.source.toList.drop (offset + bytes.length) = rest ++ suffix := by
      rw [← List.drop_drop, at_, List.drop_left]
    have more := ih (fun v h => elements v (.tail _ h)) next
    simp [skipMany, step, bind, Except.bind, more, Nat.add_assoc]

theorem skipList_wire {depth : Nat} {xs : List Value}
    (wire : CollectionHeaderWire reader.mode type header xs.length)
    (items : ItemsWire (PayloadWire reader.mode) payload xs)
    (count : xs.length ≤ reader.limits.maxCollectionSize)
    (elements : ∀ v ∈ xs, v.fieldType = .payload type ∧ Value.Fits reader.limits depth v)
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    skipField reader (depth + 1) (.payload .list) offset =
      .ok ((), offset + header.length + payload.length) := by
  rw [List.append_assoc] at at_
  have h := readCollectionHeader_wire wire count at_
  have body : reader.source.toList.drop (offset + header.length) = payload ++ suffix := by
    rw [← List.drop_drop, at_, List.drop_left]
  change skipValue reader (depth + 1) .list offset = _
  rw [skipValue]
  simpa only [compact, h, Except.mapError, bind, Except.bind] using skip_items items elements body

private theorem items_ok (wire : ItemsWire item payload values)
    (decode : ∀ {bytes value start rest}, item bytes value → reader.source.toList.drop start = bytes ++ rest →
      read start = .ok (value, start + bytes.length))
    (at_ : reader.source.toList.drop offset = payload ++ suffix) (acc : List α) :
    readList.go read values.length acc offset = .ok (acc.reverse ++ values, offset + payload.length) := by
  induction wire generalizing offset acc with
  | nil => simp [readList.go]
  | @cons bytes rest value values head tail ih =>
    rw [List.append_assoc] at at_
    have next : reader.source.toList.drop (offset + bytes.length) = rest ++ suffix := by
      rw [← List.drop_drop, at_, List.drop_left]
    simp [readList.go, decode head at_, bind, Except.bind, ih next, Nat.add_assoc]

theorem readList_wire (wire : CollectionHeaderWire reader.mode type header values.length)
    (items : ItemsWire item payload values) (fits : values.length ≤ reader.limits.maxCollectionSize)
    (decode : ∀ {bytes value start rest}, item bytes value → reader.source.toList.drop start = bytes ++ rest →
      read start = .ok (value, start + bytes.length))
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    readList reader fail type read offset = .ok (values, offset + header.length + payload.length) := by
  rw [List.append_assoc] at at_
  have h := readCollectionHeader_wire wire fits at_
  have body : reader.source.toList.drop (offset + header.length) = payload ++ suffix := by
    rw [← List.drop_drop, at_, List.drop_left]
  simp [readList, compact, h, Except.mapError, bind, Except.bind, items_ok items decode body]

theorem readList_i32_wire {ints : List Int}
    (wire : CollectionHeaderWire reader.mode .i32 header ints.length)
    (items : ItemsWire (fun bytes n => PayloadWire reader.mode bytes (.int .i32 n)) payload ints)
    (fits : ints.length ≤ reader.limits.maxCollectionSize)
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    readList reader fail .i32 (fun i =>
      ((readSigned .i32 reader.mode reader.source i).mapError Traversal.Error.compact).mapError fail) offset =
      .ok (ints, offset + header.length + payload.length) := by
  refine readList_wire wire items fits ?_ at_
  intro bytes n start rest h pos
  cases h with
  | int _ varint width range =>
    have signed := readSigned_ok_iff.mpr ⟨range, bytes, rest, pos, varint, width, rfl⟩
    simp only [signed, Except.mapError]

end Silmaril.Proofs.Formats.ThriftCompact.Wire.Collection
