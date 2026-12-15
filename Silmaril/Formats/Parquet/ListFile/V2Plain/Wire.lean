module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
public import Silmaril.Formats.Compression.Checksum.CRC32Spec

/-! Independent Compact and page witnesses. All indices refer to the
original footer slice or absolute file offsets. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain

open ThriftCompact ThriftCompact.Wire Footer.Wire
open Traversal (Field)
open Footer.ColumnOrder (Item)

structure Names where
  root : String
  outer : String
  explicitRoot : Bool

def Names.shape (n : Names) : Shape :=
  ⟨⟨none, none, if n.explicitRoot then some .required else none, n.root, some 1⟩,
   ⟨none, none, some .optional, n.outer, some 1⟩,
   ⟨none, none, some .repeated, "list", some 1⟩,
   ⟨some .int32, none, some .optional, "element", none⟩⟩

def Names.schema (n : Names) :=
  [n.shape.root, n.shape.outer, n.shape.repeated, n.shape.element]

/-- Exact struct and field spans through STOP, including nested annotation structs. -/
def Indexed (r : Traversal.Reader) (x : Item) : Prop :=
  ∃ depth bs tail, r.limits.maxDepth = depth + 1 ∧
    IndexedFieldsWire r.mode r.limits depth 0 x.start bs x.fields ∧
    x.fields.length ≤ r.limits.maxStructFields ∧ r.source.toList.drop x.start = bs ++ tail ∧
    x.stop = x.start + bs.length

structure Node (r : Traversal.Reader) (fs : List Field) (rep : Int) (name : String) : Prop where
  noType : fs.filter (·.id == 1) = []
  noLength : fs.filter (·.id == 2) = []
  repetition : FieldAt r fs 3 .i32 (IntWire r .i32) rep
  text : FieldAt r fs 4 .binary (TextWire r) name
  children : FieldAt r fs 5 .i32 (IntWire r .i32) 1

/-- Modern LIST is the sole union arm and has empty payload.
ConvertedType, if present, must independently encode LIST. -/
structure Annotation (r : Traversal.Reader) (outer : Item) : Prop where
  modern : ∃ a b c d,
    outer.fields.filter (·.id == 10) = [⟨10, .payload .struct, a, b⟩] ∧
    Indexed r ⟨a, b, [⟨3, .payload .struct, c, d⟩]⟩ ∧ Indexed r ⟨c, d, []⟩
  legacy : outer.fields.filter (·.id == 6) = [] ∨ FieldAt r outer.fields 6 .i32 (IntWire r .i32) 3

structure SchemaWire (r : Traversal.Reader) (field : Field) (n : Names) (a b c d : Item) : Prop where
  head : ∃ bs tail, CollectionHeaderWire r.mode .struct bs 4 ∧ 4 ≤ r.limits.maxCollectionSize ∧
    r.source.toList.drop field.start = bs ++ tail ∧ a.start = field.start + bs.length
  order : a.stop = b.start ∧ b.stop = c.start ∧ c.stop = d.start ∧ d.stop = field.stop
  indexed : Indexed r a ∧ Indexed r b ∧ Indexed r c ∧ Indexed r d
  root : Compatible.SchemaFields (fun _ => .int32) r a.fields n.shape.root
  outer : Node r b.fields 1 n.outer
  wrapper : Node r c.fields 2 "list"
  leaf : Int32SchemaFields r d.fields n.shape.element
  within : Footer.ColumnOrder.Slot.within r ⟨field, b⟩ ∧ Footer.ColumnOrder.Slot.within r ⟨field, d⟩
  unmarked : unannotated a = true ∧ unannotated c = true ∧ unannotated d = true
  list : Annotation r b

structure MetadataWire (r : Traversal.Reader) (fs : List Field) (n : Names) (m : Footer.Metadata) : Prop where
  indexed : Indexed r ⟨0, r.source.length, fs⟩
  plaintext : ∀ f ∈ fs, f.id ≠ 8 ∧ f.id ≠ 9
  version : FieldAt r fs 1 .i32 (IntWire r .i32) m.version
  schema : m.schema = n.schema
  items : ∃ start stop a b c d, fs.filter (·.id == 2) = [⟨2, .payload .list, start, stop⟩] ∧
    SchemaWire r ⟨2, .payload .list, start, stop⟩ n a b c d
  rows : FieldAt r fs 3 .i64 (IntWire r .i64) m.numRows
  groups : ∃ start stop, fs.filter (·.id == 4) = [⟨4, .payload .list, start, stop⟩] ∧
    StructListWire r (Int32GroupFields r) start stop m.rowGroups
  creator : OptionalFieldAt r fs 6 .binary (TextWire r) m.createdBy

structure Local (n : Names) (footer : Nat) (g : Footer.RowGroup) (c : Footer.ColumnChunk)
    (span : Footer.Span) : Prop where
  column : g.columns = [c]
  path : c.metadata.pathInSchema = [n.outer, "list", "element"]
  physical : c.metadata.physicalType = .int32
  profile : Profile c
  rows : 0 ≤ g.numRows
  size : 0 ≤ g.totalByteSize
  slots : 0 ≤ c.metadata.numValues
  expanded : 0 ≤ c.metadata.totalUncompressedSize
  interval : (span.start : Int) = c.metadata.dataPageOffset ∧
    (span.stop : Int) = c.metadata.dataPageOffset + c.metadata.totalCompressedSize ∧
    4 ≤ span.start ∧ span.start < span.stop ∧ span.stop ≤ footer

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
  groups : ∀ g ∈ metadata.rowGroups, ∃ c span, Local names footer.start g c span

def Origin.admitted {l policy} (o : Origin l policy) : Prop :=
  o.bytes.length ≤ l.file.maxFileBytes ∧ Fits l o.metadata.rowGroups

structure FrameRows (l : ListFile.Limits) (src : Bytes) (span : Footer.Span) (pos : Nat)
    (x : ListPage.V2Plain.Result) : Prop where
  header : Page.HeaderWire.WireFrame l.framing src span pos x.frame
  sizes : x.frame.value.uncompressedSize = x.frame.value.compressedSize
  cap : x.frame.value.compressedSize ≤ l.page.maxBodyBytes
  crc : ∀ c ∈ x.frame.value.crc, Compression.crc32Spec (Page.Checksum.payloadBytes src x.frame).toList = c
  status : x.checksum = x.frame.value.crc.elim .absent .valid
  slots : x.events = x.rows.flatMap ListPage.rowEvents
  body : ∃ i, x.frame.value.kind = .dataV2 i ∧ i.encoding = 0 ∧
    ListPage.V2Plain.Body l.page i (Page.Checksum.payloadBytes src x.frame) x.rows

/-- The final cursor is explicit so a prefix can stop at a damaged page. -/
inductive Chain (l : ListFile.Limits) (src : Bytes) (span : Footer.Span) : Nat → Nat → Pages → Prop
  | nil (pos : Nat) : Chain l src span pos pos []
  | cons {pos stop x ps} (here : FrameRows l src span pos x)
      (more : Chain l src span x.frame.payload.stop stop ps) : Chain l src span pos stop (x :: ps)

def Origin.Group {l policy} (o : Origin l policy) (g : Footer.RowGroup) (ps : Pages) : Prop :=
  ∃ c span, Local o.names o.footer.start g c span ∧
    Chain l.file o.bytes span span.start span.stop ps ∧ ps.length ≤ l.file.framing.maxPages ∧
    ((groupRows ps).length : Int) = g.numRows ∧ ((groupSlots ps).length : Int) = c.metadata.numValues

structure File (l : Limits) (policy : Root) extends Origin l policy where
  parts : List Pages
  ordered : List.Forall₂ toOrigin.Group metadata.rowGroups parts

/-- Exact batch cuts and the collected nested table have the same termination. -/
def Observes (r : Root) (l : Limits) (src : Bytes) (name : String) (parts : List Pages)
    (term : Arrow.Events.Termination Failure) : Prop :=
  let tables := parts.map (table name)
  readAll r l src = .ok ⟨signature name, ⟨tables.map Silmaril.Relational.AlignedColumns.ofRows, term⟩⟩ ∧
    (readAll r l src).collect = .ok ⟨⟨signature name, tables.flatten⟩, term⟩

end Silmaril.Formats.Parquet.ListFile.V2Plain
