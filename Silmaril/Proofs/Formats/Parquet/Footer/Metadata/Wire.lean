module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import Silmaril.Formats.ThriftCompact.Thms
import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
import Silmaril.Formats.ThriftCompact.Wire.Indexed.Thms

namespace Silmaril.Proofs.Formats.Parquet.Footer.Wire

open Silmaril.Formats ThriftCompact ThriftCompact.Wire Traversal
open Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Footer.Wire

variable {reader : Reader} {bytes suffix : List UInt8} {offset : Nat}

private theorem binary {payload : List UInt8}
    (wire : PayloadWire reader.mode bytes (.binary payload))
    (fits : payload.length ≤ reader.limits.maxBinaryBytes)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readBinary reader.mode reader.limits.maxBinaryBytes reader.source offset =
      .ok (.ofList payload, offset + bytes.length) := by
  cases wire with
  | @binary len _ varint width range =>
    rw [List.append_assoc] at at_
    have lengthRead : readVarint .i32 reader.mode reader.source offset =
        .ok (payload.length, offset + len.length) :=
      readVarint_ok_iff.mpr ⟨by simp [Width.bits]; omega, len, payload ++ suffix, at_, varint, width, rfl⟩
    have pos : reader.source.toList.drop (offset + len.length) = payload ++ suffix := by
      rw [← List.drop_drop, at_, List.drop_left]
    have positive : 0 < len.length := by
      generalize payload.length = n at varint
      cases varint <;> simp
    have total := congrArg List.length at_
    simp only [List.length_drop, List.length_append, Bytes.length_toList] at total
    rw [List.length_append, ← Nat.add_assoc]
    refine readBinary_ok_iff.mpr ⟨_, _, lengthRead, range, fits, rfl, ?_⟩
    refine Bytes.slice?_eq_some_iff.mpr ⟨?_, ?_, ?_⟩
    · simp
    · simp only [Option.getD_some]; omega
    · simp [pos]

public theorem readString_wire {text : String} (wire : TextWire reader bytes text)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readString reader.mode reader.limits.maxBinaryBytes reader.source offset =
      .ok (text, offset + bytes.length) := by
  have h := binary wire.1 wire.2 at_
  rw [Bytes.ofList_toList] at h
  simp [readString, h, bind, Except.bind, pure, Except.pure, String.fromUTF8?, String.fromUTF8, text.isValidUTF8]

public theorem readPath_wire {path : List String}
    (wire : ListWire reader .binary (TextWire reader) bytes path)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readPath reader offset = .ok (path, offset + bytes.length) := by
  obtain ⟨header, body, rfl, head, items, count⟩ := wire
  rw [List.length_append, ← Nat.add_assoc]
  refine readList_wire head items count ?_ at_
  intro bs text start rest h pos
  simp [Footer.string, Footer.scalar, Footer.fromTraversal, readString_wire h pos, Except.mapError]

private theorem integer {w : Width} {n : Int} (h : IntWire reader w bytes n)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    Footer.integer reader w offset = .ok (n, offset + bytes.length) := by
  cases h with
  | int _ varint width range =>
    have signed := readSigned_ok_iff.mpr ⟨range, bytes, suffix, at_, varint, width, rfl⟩
    simp [Footer.integer, Footer.scalar, Footer.fromTraversal, signed, Except.mapError]

private theorem encodings {values : List Int} (h : ListWire reader .i32 (IntWire reader .i32) bytes values)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    Footer.list reader .i32 (Footer.integer reader .i32) offset = .ok (values, offset + bytes.length) := by
  obtain ⟨header, body, rfl, head, items, count⟩ := h
  rw [List.length_append, ← Nat.add_assoc]
  exact readList_i32_wire head items count at_

variable {spans : List Field} {id : Int} {type : ValueType}

private theorem present {α β : Type} {wire : List UInt8 → α → Prop} {value : α}
    {read : Footer.Read β} {result : β} (field : FieldAt reader spans id type wire value)
    (decode : ∀ {bytes start rest}, wire bytes value → reader.source.toList.drop start = bytes ++ rest →
      read start = .ok (result, start + bytes.length)) :
    Footer.optional spans id type read = .ok (some result) ∧ Footer.required spans id type read = .ok result := by
  obtain ⟨start, bs, rest, unique, pos, body⟩ := field
  have h : Footer.optional spans id type read = .ok (some result) := by
    simp [Footer.optional, unique, decode body pos, bind, Except.bind, pure, Except.pure]
  exact ⟨h, by simp [Footer.required, h, bind, Except.bind, pure, Except.pure]⟩

private theorem requiredInt {w : Width} {n : Int} (field : FieldAt reader spans id type (IntWire reader w) n) :
    Footer.required spans id type (Footer.integer reader w) = .ok n :=
  (present field (fun h pos => integer h pos)).2

private theorem optionalInt {w : Width} {n : Option Int}
    (field : OptionalFieldAt reader spans id type (IntWire reader w) n) :
    Footer.optional spans id type (Footer.integer reader w) = .ok n := by
  cases n with
  | none =>
    unfold OptionalFieldAt at field
    simp [Footer.optional, field, pure, Except.pure]
  | some _ => exact (present field (fun h pos => integer h pos)).1

public theorem readColumnMetadata_wire {depth : Nat} {m : Footer.ColumnMetadata}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : Int32ColumnFields reader spans m) :
    readColumnMetadata reader offset = .ok (m, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  have physical : Footer.required spans 1 .i32 (Footer.physicalType reader) = .ok m.physicalType := by
    rw [fields.physical]
    refine (present fields.typeCode ?_).2
    intro bs start rest h pos
    simp [Footer.physicalType, integer h pos, bind, Except.bind, pure, Except.pure]
  have path : Footer.required spans 3 .list (Footer.list reader .binary (Footer.string reader)) =
      .ok m.pathInSchema := (present fields.path (fun h pos => readPath_wire h pos)).2
  have codes := (present fields.encodings (fun h pos => encodings h pos)).2
  simp only [readColumnMetadata, Footer.columnMetadata, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, physical, codes, path, requiredInt fields.codec,
    requiredInt fields.numValues, requiredInt fields.uncompressed, requiredInt fields.compressed,
    requiredInt fields.dataPage, optionalInt fields.indexPage, optionalInt fields.dictionaryPage,
    optionalInt fields.bloomOffset, optionalInt fields.bloomLength]

end Silmaril.Proofs.Formats.Parquet.Footer.Wire
