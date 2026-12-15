module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire
import all Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import Silmaril.Formats.ThriftCompact.Wire.Indexed.Thms

namespace Silmaril.Proofs.Formats.Parquet.Footer.Wire.Compatible

open Silmaril.Formats ThriftCompact ThriftCompact.Wire Traversal
open Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Footer.Wire
open Silmaril.Formats.Parquet.Footer.Wire.Compatible

variable {reader : Reader} {types : List String → Footer.FlatType} {bytes suffix : List UInt8}
  {offset stop : Nat} {spans : List Field} {m : Footer.Metadata}

public theorem ofStrict (w : FlatMetadataWire types reader offset stop m) :
    MetadataWire types reader offset stop m := by
  obtain ⟨d, bs, rest, fs, depth, index, count, pos, end_, fields⟩ := w
  refine ⟨d, bs, rest, fs, depth, index, count, pos, end_,
    fields.plaintext, fields.version, ?_, fields.numRows, fields.rowGroups, fields.createdBy⟩
  obtain ⟨a, b, loc, h, body, tail, ids, head, cap, wire, elems, slice, size⟩ := fields.schema
  exact ⟨a, b, loc, h, body, tail, ids, head, cap, wire, List.Forall₂.imp (fun _ _ f => .strict f) elems, slice, size⟩

public theorem element {depth : Nat} {e : Footer.SchemaElement}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : SchemaFields types reader spans e) :
    readSchemaElement reader offset = .ok (e, offset + bytes.length) := by
  cases fields with
  | strict w => exact readSchemaElement_wire nesting index count at_ w
  | requiredRoot _ noType noLength rep text children =>
    have indexed := readStruct_indexed nesting index count at_
    have n := (present children (fun h pos => integer h pos)).1
    have r : Footer.optional spans 3 .i32 (Footer.repetition reader) = .ok (some .required) := by
      refine (present rep ?_).1
      intro bs start rest h pos
      simp only [Footer.repetition, integer h pos, bind, Except.bind]
      rfl
    simp only [readSchemaElement, Footer.schemaElement, Footer.readStruct, Footer.fromTraversal, indexed,
      Except.mapError, bind, Except.bind, pure, Except.pure, absent noType, absent noLength, r, (presentText text).2, n]

private theorem schema {es : List Footer.SchemaElement}
    (wire : StructListWire reader (SchemaFields types reader) offset stop es) :
    readSchema reader offset = .ok (es, stop) :=
  indexedList (read := Footer.schemaElement reader) (fun d w c p f => element d w c p f) wire

public theorem readMetadataPrefix
    (wire : MetadataWire types reader offset stop m) :
    Footer.readMetadataPrefix reader offset = .ok (m, stop) := by
  obtain ⟨depth, bytes, rest, spans, nesting, index, count, pos, rfl, fields⟩ := wire
  have indexed := readStruct_indexed nesting index count pos
  have plain : spans.any (fun f => f.id == 8 || f.id == 9) = false := by
    simpa using fields.plaintext
  have schema : Footer.required spans 2 .list (Footer.list reader .struct (Footer.schemaElement reader)) =
      .ok m.schema := by
    obtain ⟨start, stop, unique, elements⟩ := fields.schema
    exact (presentSpan unique (schema elements)).2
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

public theorem strict_root (w : FlatMetadataWire types reader offset stop m)
    {root : Footer.SchemaElement} (first : m.schema.head? = some root) (group : root.physicalType = none) :
    root.repetition = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, fields⟩ := w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, elems, _⟩ := fields.schema
  obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp first
  rw [eq] at elems
  cases elems with
  | cons h _ => cases h <;> simp_all

public theorem root_repetition (w : MetadataWire types reader offset stop m)
    {root : Footer.SchemaElement} (first : m.schema.head? = some root) (group : root.physicalType = none) :
    root.repetition = none ∨ root.repetition = some .required := by
  obtain ⟨_, _, _, _, _, _, _, _, _, fields⟩ := w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, elems, _⟩ := fields.schema
  obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp first
  rw [eq] at elems
  cases elems with
  | cons h _ => cases h with
    | strict e => cases e <;> simp_all
    | requiredRoot => exact .inr rfl

public theorem strict_iff (w : MetadataWire types reader offset stop m)
    {root : Footer.SchemaElement} {rest : List Footer.SchemaElement}
    (shape : m.schema = root :: rest) (group : root.physicalType = none)
    (leaves : ∀ e ∈ rest, e.physicalType ≠ none) :
    FlatMetadataWire types reader offset stop m ↔ root.repetition = none := by
  refine ⟨fun h => strict_root h (by rw [shape]; rfl) group, fun omitted => ?_⟩
  have strict {fs e} (h : SchemaFields types reader fs e) (mem : e ∈ m.schema) :
      FlatSchemaFields types reader fs e := by
    cases h with
    | strict fields => exact fields
    | requiredRoot =>
      rw [shape, List.mem_cons] at mem
      rcases mem with eq | mem
      · rw [← eq] at omitted; cases omitted
      · exact False.elim (leaves _ mem rfl)
  obtain ⟨d, bs, tail, fs, depth, index, count, pos, end_, fields⟩ := w
  refine ⟨d, bs, tail, fs, depth, index, count, pos, end_,
    fields.plaintext, fields.version, ?_, fields.numRows, fields.rowGroups, fields.createdBy⟩
  obtain ⟨a, b, loc, h, body, suffix, ids, head, cap, wire, elems, slice, size⟩ := fields.schema
  refine ⟨a, b, loc, h, body, suffix, ids, head, cap, wire, ?_, slice, size⟩
  apply List.forall₂_of_length_eq_of_get elems.length_eq
  intro i hi he
  exact strict (elems.get hi he) (List.getElem_mem he)

public theorem root_code {e : Footer.SchemaElement} {code : Int}
    (w : SchemaFields types reader spans e) (group : e.physicalType = none)
    (rep : FieldAt reader spans 3 .i32 (IntWire reader .i32) code) : code = 0 := by
  cases w with
  | strict w =>
    cases w with
    | leaf => cases group
    | root _ _ missing =>
      obtain ⟨_, _, _, pos, _⟩ := rep
      rw [missing] at pos
      cases pos
  | requiredRoot _ _ _ zero =>
    exact Except.ok.inj ((requiredInt rep).symm.trans (requiredInt zero))

public theorem rejects_root {root : Footer.SchemaElement} {rest : List Footer.SchemaElement}
    (h : root.repetition = some .optional ∨ root.repetition = some .repeated) (depth : Nat) :
    Footer.schemaLeaves depth (root :: rest) = .error .schema := by
  cases count : root.numChildren <;> rcases h with h | h <;>
    simp [Footer.schemaLeaves, Footer.schemaLeavesWith, count, h] <;> rfl

end Silmaril.Proofs.Formats.Parquet.Footer.Wire.Compatible
