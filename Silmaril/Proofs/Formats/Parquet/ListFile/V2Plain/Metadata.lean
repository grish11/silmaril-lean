module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
import all Silmaril.Formats.Parquet.ListFile.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import all Silmaril.Formats.Parquet.Footer.ColumnOrder.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import Silmaril.Formats.ThriftCompact.Wire.Indexed.Thms
import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
import Silmaril.Formats.ThriftCompact.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain

open Silmaril.Formats ThriftCompact ThriftCompact.Wire Traversal
open Parquet Footer.Wire ListFile.V2Plain
open Footer.ColumnOrder (Item)

variable {reader : Traversal.Reader} {bytes suffix : List UInt8} {offset : Nat}

public theorem indexed {x : Item} (h : Indexed reader x) :
    readStruct reader x.start = .ok (x.fields, x.stop) := by
  obtain ⟨_, _, _, depth, fields, cap, pos, stop⟩ := h
  rw [stop]
  exact readStruct_indexed depth fields cap pos

private theorem signed {w : Width} {n : Int} (h : IntWire reader w bytes n)
    (pos : reader.source.toList.drop offset = bytes ++ suffix) :
    readSigned w reader.mode reader.source offset = .ok (n, offset + bytes.length) := by
  cases h with
  | int _ varint width range => exact readSigned_ok_iff.mpr ⟨range, bytes, suffix, pos, varint, width, rfl⟩

private theorem integer {w : Width} {n : Int} (h : IntWire reader w bytes n)
    (pos : reader.source.toList.drop offset = bytes ++ suffix) :
    Footer.integer reader w offset = .ok (n, offset + bytes.length) := by
  simp [Footer.integer, Footer.scalar, Footer.fromTraversal, signed h pos, Except.mapError]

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

private theorem node {x : Item} {name : String} (repeated : Bool) (ix : Indexed reader x)
    (w : Node reader x.fields (if repeated then 2 else 1) name) :
    readSchemaElement reader x.start = .ok
      (⟨none, none, some (if repeated then .repeated else .optional), name, some 1⟩, x.stop) := by
  have rep : Footer.optional x.fields 3 .i32 (Footer.repetition reader) =
      .ok (some (if repeated then .repeated else .optional)) := by
    refine (present w.repetition ?_).1
    intro bs start rest h pos
    simp only [Footer.repetition, integer h pos, bind, Except.bind]
    cases repeated <;> rfl
  simp only [readSchemaElement, Footer.schemaElement, Footer.readStruct, Footer.fromTraversal,
    indexed ix, Except.mapError, bind, Except.bind, pure, Except.pure, absent w.noType,
    absent w.noLength, rep, (presentText w.text).2, (present w.children (fun h p => integer h p)).1]

private theorem element {x : Item} {e : Footer.SchemaElement}
    (ix : Indexed reader x) (w : Compatible.SchemaFields (fun _ => .int32) reader x.fields e) :
    readSchemaElement reader x.start = .ok (e, x.stop) := by
  obtain ⟨_, _, _, depth, fields, cap, pos, stop⟩ := ix
  rw [stop]
  exact Footer.Wire.Compatible.element depth fields cap pos w

variable {a b c d : Item} {n : Names} {f : Field}

/-- Both schema readers traverse the same four original items. -/
private theorem four {α ε : Type} {fail : Traversal.Error → ε} {read : Nat → Except ε (α × Nat)}
    {a' b' c' d' : α} (w : SchemaWire reader f n a b c d)
    (ha : read a.start = .ok (a', a.stop)) (hb : read b.start = .ok (b', b.stop))
    (hc : read c.start = .ok (c', c.stop)) (hd : read d.start = .ok (d', d.stop)) :
    readList reader fail .struct read f.start = .ok ([a', b', c', d'], f.stop) := by
  obtain ⟨_, _, hdr, cap, pos, start⟩ := w.head
  obtain ⟨ab, bc, cd, stop⟩ := w.order
  simp [readList, Traversal.compact, readCollectionHeader_wire hdr cap pos, ← start,
    readList.go, ha, ab, hb, bc, hc, cd, hd, stop, Except.mapError, bind, Except.bind]

private theorem schema (w : SchemaWire reader f n a b c d) :
    readSchema reader f.start = .ok (n.schema, f.stop) := by
  obtain ⟨ha, hb, hc, hd⟩ := w.indexed
  exact four (read := readSchemaElement reader) w (element ha w.root)
    (node false hb w.outer) (node true hc w.wrapper) (element hd (.strict w.leaf))

public theorem items (w : SchemaWire reader f n a b c d) (type : f.type = .payload .list) :
    Footer.ColumnOrder.readStructList reader f = .ok [a, b, c, d] := by
  have item (x : Item) (h : Indexed reader x) :
      Footer.ColumnOrder.readItem reader x.start = .ok (x, x.stop) := by
    simp [Footer.ColumnOrder.readItem, indexed h, Except.map, Except.mapError]
  obtain ⟨ha, hb, hc, hd⟩ := w.indexed
  have list := four (fail := Footer.ColumnOrder.Error.compact) w (item a ha) (item b hb) (item c hc) (item d hd)
  simp [Footer.ColumnOrder.readStructList, type, list, bind, Except.bind, pure, Except.pure]

public theorem annotation (h : Annotation reader b) : ListFile.checkList reader b = .ok () := by
  obtain ⟨_, _, _, _, modern, logical, payload⟩ := h.modern
  simp [ListFile.checkList, Footer.ColumnOrder.field?, modern, indexed logical, indexed payload,
    Except.mapError, bind, Except.bind]
  rcases h.legacy with no | ⟨_, _, _, unique, pos, legacy⟩
  · simp [no, ListFile.checkConvertedList, pure, Except.pure]
  · simp [unique, ListFile.checkConvertedList, signed legacy pos, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem metadata {m : Footer.Metadata} (w : MetadataWire reader spans n m) :
    Footer.readMetadataPrefix reader 0 = .ok (m, reader.source.length) := by
  have plain : spans.any (fun f => f.id == 8 || f.id == 9) = false := by simpa using w.plaintext
  have sch : Footer.required spans 2 .list (Footer.list reader .struct (Footer.schemaElement reader)) =
      .ok m.schema := by
    obtain ⟨_, _, _, _, _, _, unique, fields⟩ := w.items
    rw [w.schema]
    exact (presentSpan unique (schema fields)).2
  have groups : Footer.required spans 4 .list (Footer.list reader .struct (Footer.rowGroup reader)) =
      .ok m.rowGroups := by
    obtain ⟨_, _, unique, fields⟩ := w.groups
    exact (presentSpan unique (readRowGroups_wire fields)).2
  have creator : Footer.optional spans 6 .binary (Footer.string reader) = .ok m.createdBy := by
    have text := w.creator
    cases h : m.createdBy with
    | none => rw [h] at text; exact absent text
    | some _ => rw [h] at text; exact (presentText text).1
  simp only [Footer.readMetadataPrefix, Footer.readStruct, Footer.fromTraversal, indexed w.indexed,
    Except.mapError, bind, Except.bind, pure, Except.pure, plain, Bool.false_eq_true, ite_false,
    (present w.version (fun h p => integer h p)).2, sch, (present w.rows (fun h p => integer h p)).2,
    groups, creator]

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain
