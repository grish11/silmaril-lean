module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import all Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire
import all Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import Silmaril.Formats.ThriftCompact.Wire.Indexed.Thms

namespace Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed

open Silmaril.Formats ThriftCompact ThriftCompact.Wire Traversal
open Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Footer.Wire
open Silmaril.Formats.Parquet.Footer.Wire.Fixed

variable {reader : Reader} {bytes suffix : List UInt8} {offset stop : Nat} {spans : List Field}

private theorem typeCode (field : FieldAt reader spans 1 .i32 (IntWire reader .i32) 7) :
    Footer.optional spans 1 .i32 (Footer.physicalType reader) = .ok (some .fixedLenByteArray) ∧
    Footer.required spans 1 .i32 (Footer.physicalType reader) = .ok .fixedLenByteArray := by
  refine present field ?_
  intro bs start rest h pos
  simp [Footer.physicalType, integer h pos, bind, Except.bind, pure, Except.pure]

public theorem readColumnMetadata_wire {depth : Nat} {m : Footer.ColumnMetadata}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : ColumnFields reader spans m) :
    readColumnMetadata reader offset = .ok (m, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  have physical : Footer.required spans 1 .i32 (Footer.physicalType reader) = .ok m.physicalType := by
    rw [fields.physical]
    exact (typeCode fields.typeCode).2
  have path : Footer.required spans 3 .list (Footer.list reader .binary (Footer.string reader)) =
      .ok m.pathInSchema := (present fields.path (fun h pos => readPath_wire h pos)).2
  have codes := (present fields.encodings (fun h pos => encodings h pos)).2
  simp only [readColumnMetadata, Footer.columnMetadata, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, physical, codes, path, requiredInt fields.codec,
    requiredInt fields.numValues, requiredInt fields.uncompressed, requiredInt fields.compressed,
    requiredInt fields.dataPage, optionalInt fields.indexPage, optionalInt fields.dictionaryPage,
    optionalInt fields.bloomOffset, optionalInt fields.bloomLength]

private theorem readColumnChunk_wire {depth : Nat} {chunk : Footer.ColumnChunk}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : ChunkFields reader spans chunk) :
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

private theorem readRowGroup_wire {depth : Nat} {group : Footer.RowGroup}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : GroupFields reader spans group) :
    readRowGroup reader offset = .ok (group, offset + bytes.length) := by
  have indexed := readStruct_indexed nesting index count at_
  have columns : Footer.required spans 1 .list (Footer.list reader .struct (Footer.columnChunk reader)) =
      .ok group.columns := by
    obtain ⟨start, stop, unique, items⟩ := fields.columns
    have cols := indexedList (read := Footer.columnChunk reader)
      (fun d w c p f => readColumnChunk_wire d w c p f) items
    exact (presentSpan unique cols).2
  simp only [readRowGroup, Footer.rowGroup, Footer.readStruct, Footer.fromTraversal, indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, columns, requiredInt fields.totalByteSize,
    requiredInt fields.numRows, optionalInt fields.fileOffset, optionalInt fields.totalCompressedSize]

private theorem readRowGroups_wire {stop : Nat} {groups : List Footer.RowGroup}
    (wire : StructListWire reader (GroupFields reader) offset stop groups) :
    readRowGroups reader offset = .ok (groups, stop) :=
  indexedList (read := Footer.rowGroup reader) (fun d w c p f => readRowGroup_wire d w c p f) wire

public theorem readSchemaElement_wire {depth : Nat} {element : Footer.SchemaElement}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : SchemaFields reader spans element) :
    readSchemaElement reader offset = .ok (element, offset + bytes.length) := by
  cases fields with
  | root _ base => exact Footer.Wire.Compatible.element nesting index count at_ base
  | leaf nullable physical length rep text noChildren =>
    have indexed := readStruct_indexed nesting index count at_
    have len := (present length (fun h pos => integer h pos)).1
    have r : Footer.optional spans 3 .i32 (Footer.repetition reader) =
        .ok (some (if nullable then .optional else .required)) := by
      refine (present rep ?_).1
      intro bs start rest h pos
      simp only [Footer.repetition, integer h pos, bind, Except.bind]
      cases nullable <;> rfl
    simp only [readSchemaElement, Footer.schemaElement, Footer.readStruct, Footer.fromTraversal, indexed,
      Except.mapError, bind, Except.bind, pure, Except.pure,
      (typeCode physical).1, len, r, (presentText text).2, absent noChildren]

private theorem readSchema_wire {stop : Nat} {schema : List Footer.SchemaElement}
    (wire : StructListWire reader (SchemaFields reader) offset stop schema) :
    readSchema reader offset = .ok (schema, stop) :=
  indexedList (read := Footer.schemaElement reader) (fun d w c p f => readSchemaElement_wire d w c p f) wire

public theorem readMetadataPrefix_wire {r : Root} {stop : Nat} {m : Footer.Metadata}
    (wire : MetadataWire r reader offset stop m) :
    Footer.readMetadataPrefix reader offset = .ok (m, stop) := by
  obtain ⟨depth, bytes, rest, spans, nesting, index, count, pos, rfl, fields⟩ := wire.2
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

end Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed
