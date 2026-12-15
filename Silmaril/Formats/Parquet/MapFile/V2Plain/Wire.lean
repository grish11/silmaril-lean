module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Defs
public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
public import Silmaril.Formats.Parquet.MapPage.V2Plain.Wire

/-! Independent Compact and page witnesses. All indices refer to the
original footer slice or absolute file offsets. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain

open ThriftCompact ThriftCompact.Wire Footer.Wire
open Traversal (Field)
open Footer.ColumnOrder (Item)

export ListFile.V2Plain (Indexed)

structure Node (r : Traversal.Reader) (fs : List Field) (rep count : Int) (name : String) : Prop where
  noType : fs.filter (·.id == 1) = []
  noLength : fs.filter (·.id == 2) = []
  repetition : FieldAt r fs 3 .i32 (IntWire r .i32) rep
  text : FieldAt r fs 4 .binary (TextWire r) name
  children : FieldAt r fs 5 .i32 (IntWire r .i32) count

/-- Modern MAP is the sole union arm and has empty payload.
ConvertedType, if present, must independently encode MAP. -/
structure Annotation (r : Traversal.Reader) (outer : Item) : Prop where
  modern : ∃ a b c d,
    outer.fields.filter (·.id == 10) = [⟨10, .payload .struct, a, b⟩] ∧
    Indexed r ⟨a, b, [⟨2, .payload .struct, c, d⟩]⟩ ∧ Indexed r ⟨c, d, []⟩
  legacy : outer.fields.filter (·.id == 6) = [] ∨ FieldAt r outer.fields 6 .i32 (IntWire r .i32) 1

structure SchemaWire (r : Traversal.Reader) (field : Field) (n : Names) (a b c d e : Item) : Prop where
  head : ∃ bs tail, CollectionHeaderWire r.mode .struct bs 5 ∧ 5 ≤ r.limits.maxCollectionSize ∧
    r.source.toList.drop field.start = bs ++ tail ∧ a.start = field.start + bs.length
  order : a.stop = b.start ∧ b.stop = c.start ∧ c.stop = d.start ∧ d.stop = e.start ∧ e.stop = field.stop
  indexed : Indexed r a ∧ Indexed r b ∧ Indexed r c ∧ Indexed r d ∧ Indexed r e
  root : Compatible.SchemaFields (fun _ => .int32) r a.fields n.top
  outer : Node r b.fields 1 1 n.outer
  wrapper : Node r c.fields 2 2 "key_value"
  key : Int32SchemaFields r d.fields keyNode
  value : Int32SchemaFields r e.fields valueNode
  unmarked : ListFile.unannotated a = true ∧ ListFile.unannotated c = true ∧
    ListFile.unannotated d = true ∧ ListFile.unannotated e = true
  map : Annotation r b

structure MetadataWire (r : Traversal.Reader) (fs : List Field) (n : Names) (m : Footer.Metadata) : Prop where
  indexed : Indexed r ⟨0, r.source.length, fs⟩
  plaintext : ∀ f ∈ fs, f.id ≠ 8 ∧ f.id ≠ 9
  version : FieldAt r fs 1 .i32 (IntWire r .i32) m.version
  schema : m.schema = n.schema
  items : ∃ start stop a b c d e, fs.filter (·.id == 2) = [⟨2, .payload .list, start, stop⟩] ∧
    SchemaWire r ⟨2, .payload .list, start, stop⟩ n a b c d e
  rows : FieldAt r fs 3 .i64 (IntWire r .i64) m.numRows
  groups : ∃ start stop, fs.filter (·.id == 4) = [⟨4, .payload .list, start, stop⟩] ∧
    StructListWire r (Int32GroupFields r) start stop m.rowGroups
  creator : OptionalFieldAt r fs 6 .binary (TextWire r) m.createdBy

structure Column (footer : Nat) (path : List String) (c : Footer.ColumnChunk) (span : Footer.Span) : Prop where
  pathEq : c.metadata.pathInSchema = path
  physical : c.metadata.physicalType = .int32
  profile : Profile c
  slots : 0 ≤ c.metadata.numValues
  expanded : 0 ≤ c.metadata.totalUncompressedSize
  interval : (span.start : Int) = c.metadata.dataPageOffset ∧
    (span.stop : Int) = c.metadata.dataPageOffset + c.metadata.totalCompressedSize ∧
    4 ≤ span.start ∧ span.start < span.stop ∧ span.stop ≤ footer

structure Binding where
  key : Footer.ColumnChunk
  value : Footer.ColumnChunk
  keys : Footer.Span
  values : Footer.Span

def Binding.span (b : Binding) : MapPage.V2Plain.Side → Footer.Span
  | .key => b.keys
  | .value => b.values

structure Local (n : Names) (footer : Nat) (g : Footer.RowGroup) (b : Binding) : Prop where
  columns : g.columns = [b.key, b.value]
  rows : 0 ≤ g.numRows
  size : 0 ≤ g.totalByteSize
  key : Column footer [n.outer, "key_value", "key"] b.key b.keys
  value : Column footer [n.outer, "key_value", "value"] b.value b.values

structure Origin (l : Limits) (policy : Root) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  names : Names
  root : policy = .strict → names.explicitRoot = false
  framed : Footer.Framed l.file.snapshot.footer.maxFooterBytes bytes footer
  wire : ∃ fs, MetadataWire
    ⟨Footer.fileBytes bytes footer.start footer.stop, l.file.snapshot.footer.compact, l.file.snapshot.footer.varintMode⟩
    fs names metadata
  version : metadata.version = 1 ∨ metadata.version = 2
  depth : 4 ≤ l.file.snapshot.maxSchemaDepth
  rows : metadata.numRows = (metadata.rowGroups.map (·.numRows)).sum
  groups : ∀ g ∈ metadata.rowGroups, ∃ b, Local names footer.start g b

def Origin.admitted {l policy} (o : Origin l policy) : Prop :=
  o.bytes.length ≤ l.file.maxFileBytes ∧ Fits l o.metadata.rowGroups

open MapPage.V2Plain (Chunk Pages Side Frame)

/-- Counts and ordered projections on the two original chunks. Page
counts and row cuts may be different. -/
structure Paired {l policy} (o : Origin l policy) (g : Footer.RowGroup) (b : Binding)
    (ks vs : Pages) (rs : List Row) : Prop where
  binding : Local o.names o.footer.start g b
  key : Chunk .key o.bytes (leaf l.file b.keys) ks
  value : Chunk .value o.bytes (leaf l.file b.values) vs
  keys : MapPage.V2Plain.rows ks = rs.map MapPage.V2Plain.keys
  values : MapPage.V2Plain.rows vs = rs.map MapPage.V2Plain.values
  rows : (rs.length : Int) = g.numRows
  keyCount : ((MapPage.V2Plain.slots ks).length : Int) = b.key.metadata.numValues
  valueCount : ((MapPage.V2Plain.slots vs).length : Int) = b.value.metadata.numValues

def Origin.Group {l policy} (o : Origin l policy) (g : Footer.RowGroup) (rs : List Row) : Prop :=
  ∃ b ks vs, Paired o g b ks vs rs

/-- A leaf prefix ends at the original cursor of a damaged page. -/
inductive Before (side : Side) (src : Bytes) (l : MapPage.V2Plain.Leaf) : Nat → Nat → Nat → Prop
  | nil (pos : Nat) : Before side src l pos pos 0
  | cons {pos stop n x} (here : Frame side src l pos x)
      (rest : Before side src l x.frame.payload.stop stop n) : Before side src l pos stop (n + 1)

structure File (l : Limits) (policy : Root) extends Origin l policy where
  parts : List (List Row)
  ordered : List.Forall₂ toOrigin.Group metadata.rowGroups parts

/-- Exact batch cuts and the collected nested table have the same termination. -/
def Observes (r : Root) (l : Limits) (src : Bytes) (name : String) (parts : List (List Row))
    (term : Arrow.Events.Termination Failure) : Prop :=
  let tables := parts.map (table name)
  readAll r l src = .ok ⟨signature name, ⟨tables.map Silmaril.Relational.AlignedColumns.ofRows, term⟩⟩ ∧
    (readAll r l src).collect = .ok ⟨⟨signature name, tables.flatten⟩, term⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain
