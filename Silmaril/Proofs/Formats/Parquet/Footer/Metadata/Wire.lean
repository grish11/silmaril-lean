module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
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

private theorem presentSpan {α : Type} {read : Footer.Read α} {result : α} {start stop : Nat}
    (unique : spans.filter (·.id == id) = [⟨id, .payload type, start, stop⟩])
    (decoded : read start = .ok (result, stop)) :
    Footer.optional spans id type read = .ok (some result) ∧ Footer.required spans id type read = .ok result := by
  have h : Footer.optional spans id type read = .ok (some result) := by
    simp [Footer.optional, unique, decoded, bind, Except.bind, pure, Except.pure]
  exact ⟨h, by simp [Footer.required, h, bind, Except.bind, pure, Except.pure]⟩

private theorem present {α β : Type} {wire : List UInt8 → α → Prop} {value : α}
    {read : Footer.Read β} {result : β} (field : FieldAt reader spans id type wire value)
    (decode : ∀ {bytes start rest}, wire bytes value → reader.source.toList.drop start = bytes ++ rest →
      read start = .ok (result, start + bytes.length)) :
    Footer.optional spans id type read = .ok (some result) ∧ Footer.required spans id type read = .ok result := by
  obtain ⟨start, bs, rest, unique, pos, body⟩ := field
  exact presentSpan unique (decode body pos)

private theorem absent {α : Type} {read : Footer.Read α} (field : spans.filter (·.id == id) = []) :
    Footer.optional spans id type read = .ok none := by
  simp [Footer.optional, field, pure, Except.pure]

private theorem presentText {text : String} (field : FieldAt reader spans id .binary (TextWire reader) text) :
    Footer.optional spans id .binary (Footer.string reader) = .ok (some text) ∧
    Footer.required spans id .binary (Footer.string reader) = .ok text := by
  refine present field ?_
  intro bs start rest h pos
  simp [Footer.string, Footer.scalar, Footer.fromTraversal, readString_wire h pos, Except.mapError]

private theorem presentType {t : Footer.FlatType} (field : FieldAt reader spans 1 .i32 (IntWire reader .i32) t.code) :
    Footer.optional spans 1 .i32 (Footer.physicalType reader) = .ok (some t.physical) ∧
    Footer.required spans 1 .i32 (Footer.physicalType reader) = .ok t.physical := by
  refine present field ?_
  intro bs start rest h pos
  cases t <;> simp [Footer.physicalType, integer h pos, Footer.FlatType.code, Footer.FlatType.physical,
    bind, Except.bind, pure, Except.pure]

private theorem requiredInt {w : Width} {n : Int} (field : FieldAt reader spans id type (IntWire reader w) n) :
    Footer.required spans id type (Footer.integer reader w) = .ok n :=
  (present field (fun h pos => integer h pos)).2

private theorem optionalInt {w : Width} {n : Option Int}
    (field : OptionalFieldAt reader spans id type (IntWire reader w) n) :
    Footer.optional spans id type (Footer.integer reader w) = .ok n := by
  cases n with
  | none => exact absent field
  | some _ => exact (present field (fun h pos => integer h pos)).1

variable {types : List String → Footer.FlatType}

public theorem readColumnMetadata_wire {depth : Nat} {m : Footer.ColumnMetadata}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : FlatColumnFields types reader spans m) :
    readColumnMetadata reader offset = .ok (m, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  have physical : Footer.required spans 1 .i32 (Footer.physicalType reader) = .ok m.physicalType := by
    rw [fields.physical]
    exact (presentType fields.typeCode).2
  have path : Footer.required spans 3 .list (Footer.list reader .binary (Footer.string reader)) =
      .ok m.pathInSchema := (present fields.path (fun h pos => readPath_wire h pos)).2
  have codes := (present fields.encodings (fun h pos => encodings h pos)).2
  simp only [readColumnMetadata, Footer.columnMetadata, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, physical, codes, path, requiredInt fields.codec,
    requiredInt fields.numValues, requiredInt fields.uncompressed, requiredInt fields.compressed,
    requiredInt fields.dataPage, optionalInt fields.indexPage, optionalInt fields.dictionaryPage,
    optionalInt fields.bloomOffset, optionalInt fields.bloomLength]

public theorem readColumnChunk_wire {depth : Nat} {chunk : Footer.ColumnChunk}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : FlatChunkFields types reader spans chunk) :
    readColumnChunk reader offset = .ok (chunk, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  have plain : spans.any (fun f => f.id == 8 || f.id == 9) = false := by
    simpa using fields.plaintext
  have localFile : ∃ path, Footer.optional spans 1 .binary (Footer.string reader) = .ok path ∧
      path.any (· != "") = false := by
    rcases fields.localFile with missing | empty
    · exact ⟨none, absent missing, rfl⟩
    · exact ⟨some "", (presentText empty).1, by decide⟩
  obtain ⟨path, file, localPath⟩ := localFile
  have metadata : Footer.required spans 3 .struct (Footer.columnMetadata reader) = .ok chunk.metadata := by
    obtain ⟨start, bs, rest, d, inner, unique, pos, depth, body, size, typed⟩ := fields.metadata
    exact (presentSpan unique (readColumnMetadata_wire depth body size pos typed)).2
  simp only [readColumnChunk, Footer.columnChunk, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, plain, file, localPath, Bool.false_eq_true,
    ite_false, requiredInt fields.fileOffset, metadata, optionalInt fields.offsetIndexOffset,
    optionalInt fields.offsetIndexLength, optionalInt fields.columnIndexOffset, optionalInt fields.columnIndexLength]

/-- Typed struct callbacks restart with the full depth budget. The sequence
pins each element's absolute cursor, including the byte after its STOP. -/
private theorem indexedItems {α : Type} {read : Footer.Read α} {typed : List Field → α → Prop}
    {items : List α} {indices : List (List Field)} {depth : Nat}
    (decode : ∀ {d start bs fs rest value}, reader.limits.maxDepth = d + 1 →
      IndexedFieldsWire reader.mode reader.limits d 0 start bs fs → fs.length ≤ reader.limits.maxStructFields →
      reader.source.toList.drop start = bs ++ rest → typed fs value → read start = .ok (value, start + bs.length))
    (budget : reader.limits.maxDepth = depth)
    (wire : IndexedStructsWire reader.mode reader.limits depth offset bytes indices)
    (fields : List.Forall₂ typed indices items)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) (acc : List α) :
    readList.go read indices.length acc offset = .ok (acc.reverse ++ items, offset + bytes.length) := by
  induction fields generalizing depth offset bytes acc with
  | nil => cases wire; simp [readList.go]
  | cons typed _ ih =>
    cases wire with
    | @cons d _ first _ rest _ head count tail =>
      rw [List.append_assoc] at at_
      have step := decode budget head count at_ typed
      have next : reader.source.toList.drop (offset + first.length) = rest ++ suffix := by
        rw [← List.drop_drop, at_, List.drop_left]
      simp [readList.go, step, bind, Except.bind, ih budget tail next, Nat.add_assoc]

private theorem indexedList {α : Type} {read : Footer.Read α} {typed : List Field → α → Prop}
    {stop : Nat} {values : List α}
    (decode : ∀ {d start bs fs rest value}, reader.limits.maxDepth = d + 1 →
      IndexedFieldsWire reader.mode reader.limits d 0 start bs fs → fs.length ≤ reader.limits.maxStructFields →
      reader.source.toList.drop start = bs ++ rest → typed fs value → read start = .ok (value, start + bs.length))
    (wire : StructListWire reader typed offset stop values) :
    Footer.list reader .struct read offset = .ok (values, stop) := by
  obtain ⟨header, bytes, suffix, indices, head, count, index, fields, at_, rfl⟩ := wire
  rw [List.append_assoc] at at_
  have hdr := readCollectionHeader_wire head count at_
  have pos : reader.source.toList.drop (offset + header.length) = bytes ++ suffix := by
    rw [← List.drop_drop, at_, List.drop_left]
  have items := indexedItems decode rfl index fields pos []
  simp [Footer.list, readList, Traversal.compact, hdr, Except.mapError, bind, Except.bind, items]

public theorem readColumnChunks_wire {header : List UInt8} {indices : List (List Field)}
    {chunks : List Footer.ColumnChunk}
    (head : CollectionHeaderWire reader.mode .struct header indices.length)
    (count : indices.length ≤ reader.limits.maxCollectionSize)
    (index : IndexedStructsWire reader.mode reader.limits reader.limits.maxDepth
      (offset + header.length) bytes indices)
    (fields : List.Forall₂ (FlatChunkFields types reader) indices chunks)
    (at_ : reader.source.toList.drop offset = header ++ bytes ++ suffix) :
    readColumnChunks reader offset = .ok (chunks, offset + header.length + bytes.length) :=
  indexedList (read := Footer.columnChunk reader) (typed := FlatChunkFields types reader)
    (fun d w c p f => readColumnChunk_wire d w c p f)
    ⟨header, bytes, suffix, indices, head, count, index, fields, at_, rfl⟩

public theorem readRowGroup_wire {depth : Nat} {group : Footer.RowGroup}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : FlatGroupFields types reader spans group) :
    readRowGroup reader offset = .ok (group, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  have columns : Footer.required spans 1 .list (Footer.list reader .struct (Footer.columnChunk reader)) =
      .ok group.columns := by
    obtain ⟨start, stop, unique, header, body, rest, indices, head, cap, chunks, typed, pos, rfl⟩ := fields.columns
    exact (presentSpan unique (readColumnChunks_wire head cap chunks typed pos)).2
  simp only [readRowGroup, Footer.rowGroup, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, columns, requiredInt fields.totalByteSize,
    requiredInt fields.numRows, optionalInt fields.fileOffset, optionalInt fields.totalCompressedSize]

public theorem readRowGroups_wire {stop : Nat} {groups : List Footer.RowGroup}
    (wire : StructListWire reader (FlatGroupFields types reader) offset stop groups) :
    readRowGroups reader offset = .ok (groups, stop) :=
  indexedList (read := Footer.rowGroup reader) (fun d w c p f => readRowGroup_wire d w c p f) wire

public theorem readSchemaElement_wire {depth : Nat} {element : Footer.SchemaElement}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : FlatSchemaFields types reader spans element) :
    readSchemaElement reader offset = .ok (element, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  simp only [readSchemaElement, Footer.schemaElement, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases fields with
  | root noType noLength noRep text children =>
    have n := (present children (fun h pos => integer h pos)).1
    simp only [absent noType, absent noLength, absent noRep, (presentText text).2, n]
  | leaf nullable physical noLength rep text noChildren =>
    have r : Footer.optional spans 3 .i32 (Footer.repetition reader) =
        .ok (some (if nullable then .optional else .required)) := by
      refine (present rep ?_).1
      intro bs start rest h pos
      simp only [Footer.repetition, integer h pos, bind, Except.bind]
      cases nullable <;> rfl
    simp only [(presentType physical).1, absent noLength, r, (presentText text).2, absent noChildren]

public theorem readSchema_wire {stop : Nat} {schema : List Footer.SchemaElement}
    (wire : StructListWire reader (FlatSchemaFields types reader) offset stop schema) :
    readSchema reader offset = .ok (schema, stop) :=
  indexedList (read := Footer.schemaElement reader) (fun d w c p f => readSchemaElement_wire d w c p f) wire

public theorem readMetadataPrefix_wire {stop : Nat} {m : Footer.Metadata}
    (wire : FlatMetadataWire types reader offset stop m) :
    Footer.readMetadataPrefix reader offset = .ok (m, stop) := by
  obtain ⟨depth, bytes, rest, spans, nesting, index, count, pos, rfl, fields⟩ := wire
  have indexed := readStruct_indexed nesting index count pos
  have plain : spans.any (fun f => f.id == 8 || f.id == 9) = false := by
    simpa using fields.plaintext
  have schema : Footer.required spans 2 .list (Footer.list reader .struct (Footer.schemaElement reader)) =
      .ok m.schema := by
    obtain ⟨start, stop, unique, elements⟩ := fields.schema
    exact (presentSpan unique (readSchema_wire elements)).2
  have groups : Footer.required spans 4 .list (Footer.list reader .struct (Footer.rowGroup reader)) =
      .ok m.rowGroups := by
    obtain ⟨start, stop, unique, items⟩ := fields.rowGroups
    exact (presentSpan unique (readRowGroups_wire items)).2
  have creator : Footer.optional spans 6 .binary (Footer.string reader) = .ok m.createdBy := by
    have text := fields.createdBy
    cases h : m.createdBy with
    | none => rw [h] at text; exact absent text
    | some _ => rw [h] at text; exact (presentText text).1
  simp only [Footer.readMetadataPrefix, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, plain, Bool.false_eq_true, ite_false,
    requiredInt fields.version, schema, requiredInt fields.numRows, groups, creator]

end Silmaril.Proofs.Formats.Parquet.Footer.Wire
