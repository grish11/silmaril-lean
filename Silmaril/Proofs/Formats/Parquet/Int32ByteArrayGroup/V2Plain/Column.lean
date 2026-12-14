module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Parquet.FlatColumn.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column

open Silmaril.Formats
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
open FlatColumn.Expanded.OrderedInt32 (Column)

variable {limits : Limits} {layout : FlatColumn.Layout} {span : Footer.Span}

theorem callbackPages_eq {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {source : Bytes}
    {actual frames : List Page.Frame} {decoded pages : List (List (Option Int32))}
    (codec : metadata.codec = 0)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing source span frames)
    (witness : List.Forall₂ (FrameSlots layout metadata.codec source) frames pages)
    (parsed : Page.readChunk limits.column.framing source span = .ok actual)
    (calls : List.Forall₂ (FlatColumn.CallbackWire (decodeInt32 limits layout) leaf metadata source) actual decoded) :
    actual = frames ∧ decoded = pages := by
  have same := Except.ok.inj (parsed.symm.trans (Page.HeaderWire.readChunk_wire wire))
  subst actual
  refine ⟨rfl, ?_⟩
  clear wire parsed
  induction witness generalizing decoded with
  | nil => cases calls; rfl
  | cons page rest ih =>
    cases calls with
    | cons call tail => rw [decodeInt32_eq codec page call.1, ih tail]

variable {snapshot : Snapshot.Checked} {name : String} {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩}
  {group : Footer.RowGroup} {column : Footer.ColumnChunk} {expected : List (Option Int32)}

/-- Expose the serialized frames and per-page slots from either ChunkBytes relation. -/
private theorem column_pages (h : Column limits.column.framing group column span .uncompressed expected layout binding) :
    ∃ frames pages, Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames ∧
      List.Forall₂ (FrameSlots layout column.metadata.codec snapshot.bytes) frames pages ∧ expected = pages.flatten := by
  obtain ⟨_, _, _, pin, _⟩ := h.facts.2.1
  rw [pin]
  cases layout
  case' required => obtain ⟨_, rfl, _, ⟨_, _, wire, pages, order, _⟩, _⟩ := h
  case' optional => obtain ⟨_, ⟨_, wire, _, _, _, _, pages, order, _⟩, _⟩ := h
  all_goals exact ⟨_, _, wire, pages, order⟩

theorem readColumn_eq {index : Nat} {observed : List (Option Int32)}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some column)
    (witness : Column limits.column.framing group column span .uncompressed expected layout binding)
    (read : FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index = .ok observed) : observed = expected := by
  obtain ⟨_, _, _, _, _, g, c, _, _, _, codec, s, parsed, _, calls, flat, _⟩ := FlatColumn.readColumn_wire read
  cases Option.some.inj (g.symm.trans atGroup)
  cases Option.some.inj (c.symm.trans atColumn)
  cases Option.some.inj (s.symm.trans witness.facts.1)
  obtain ⟨_, _, wire, pages, order⟩ := column_pages witness
  rw [flat, order, (callbackPages_eq codec wire pages parsed calls).2]

open Page.HeaderWire
open ThriftCompact.Wire

/-- Each projected Compact field has a payload in the wire grammar. -/
private theorem field_payload {mode : ThriftCompact.VarintMode} {previous id : Int}
    {bytes : List UInt8} {fields : List (Int × Value)} {value : Value}
    (h : FieldsWire mode previous bytes fields) (found : value ∈ values fields id) :
    ∃ payload, PayloadWire mode payload value := by
  obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp found
  have inFields := (List.mem_filter.mp mem).1
  clear found mem
  induction fields generalizing previous bytes with
  | nil => simp at inFields
  | cons _ _ ih =>
    cases h with
    | field _ p rest =>
      rcases List.mem_cons.mp inFields with rfl | tail
      · exact ⟨_, p⟩
      · exact ih rest tail

private theorem count_bound {mode : ThriftCompact.VarintMode} {bytes : List UInt8}
    {fields : List (Int × Value)} {id : Int} {n : Nat}
    (h : FieldsWire mode 0 bytes fields) (count : CountAt fields id n) : n < 2 ^ 31 := by
  obtain ⟨_, p⟩ := field_payload h (count.symm ▸ List.mem_singleton_self _)
  cases p with
  | int _ _ _ range =>
    have upper : (n : Int) < 2 ^ 31 := range.2
    omega

/-- The two fixed numeric bounds in the callback follow from signed i32 header fields. -/
private theorem header_bounds {limits : Page.HeaderLimits} {bytes : List UInt8} {header : Page.Header}
    (wire : HeaderV2Wire limits bytes header) :
    header.compressedSize < 2 ^ 31 ∧ FlatColumn.pageSlots header < Hybrid.runLimit := by
  obtain ⟨_, fields, _, hdr⟩ := wire
  obtain ⟨_, data, inner, kind, detail⟩ := hdr.detail
  obtain ⟨_, p⟩ := field_payload fields (inner.symm ▸ List.mem_singleton_self _)
  cases p with
  | struct body =>
    rw [FlatColumn.pageSlots, kind]
    exact ⟨count_bound fields hdr.compressed, count_bound body detail.valueCount⟩

open FlatColumn (pageSlots admitPage runPage)
open Plain.ByteArray.File (policy)

/-- Walk the same indexed frames twice, as the column reader does. -/
private theorem walk {limits : Limits} {layout : FlatColumn.Layout} {source : Bytes} {span : Footer.Span}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {frames : List Page.Frame} {pages : List (List (Option Int32))} {start stop : Nat}
    (codec : metadata.codec = 0) (rep : leaf.repetition = some layout.repetition)
    (wire : WireChain limits.column.framing source span start stop frames)
    (slots : List.Forall₂ (FrameSlots layout metadata.codec source) frames pages)
    (caps : ∀ f ∈ frames, f.value.crc = none ∧ f.value.compressedSize ≤ limits.column.maxPageBytes)
    (rows : pages.flatten.length ≤ limits.column.maxRows)
    {ε : Type} (failure : Page.Frame × Nat → FlatColumn.PageError FlatScan.AdapterError → ε) (i : Nat) :
    ((frames.zipIdx i).forM fun e =>
      (admitPage .uncompressed limits.column policy layout e.1.value).mapError (failure e)) = .ok () ∧
    (frames.map (pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    ((frames.zipIdx i).mapM fun e =>
      (runPage .uncompressed limits.column (decodeInt32 limits layout) leaf metadata source e.1).mapError
        (failure e)) = .ok pages := by
  induction slots generalizing start i with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons f xs fs ps page rest ih =>
    cases wire with
    | cons here tail =>
      obtain ⟨crc, cap⟩ := caps f (by simp)
      obtain ⟨size, run⟩ := header_bounds here.headerWire
      have h := codec ▸ page
      obtain ⟨_, facts⟩ := h.facts
      have len := h.length
      simp only [List.flatten_cons, List.length_append] at rows
      have fits : PageFits limits.column f.value :=
        ⟨size, facts.sizes ▸ size, cap, facts.sizes ▸ cap, run, by omega⟩
      have admit := (admitPage_iff_no_crc (ε := FlatScan.AdapterError) h fits).mpr crc
      have read := runPage_ok codec page fits rep
      obtain ⟨admitted, count, decoded⟩ := ih tail (fun g hg => caps g (by simp [hg])) (by omega) (i + 1)
      simp [List.zipIdx_cons, List.forM_cons, List.mapM_cons, admit, read, count, decoded, len]
      exact ⟨admitted, rfl⟩

private theorem locate_ok
    (witness : Column limits.column.framing group column span .uncompressed expected layout binding)
    (fits : ColumnFits limits.column snapshot.bytes group column span) :
    FlatColumn.locateChunk .uncompressed limits.column policy ⟨name, .int32, layout⟩
      binding.leaf group column.metadata snapshot.footer.start = .ok span := by
  obtain ⟨s, ⟨path, physical, plain, codec, dict, idx, n⟩, _⟩ := witness.facts
  have tags : ¬ ∃ x ∈ column.metadata.encodings, x ≠ 0 ∧ x ≠ 3 := by
    rintro ⟨x, hx, a, b⟩
    exact (fits.encodings x hx).elim a b
  simp [FlatColumn.locateChunk, binding.leafName, path, physical, n, codec, FlatColumn.CodecProfile.id,
    FlatColumn.Expanded.RequiredChunk.ChunkCodec.id, policy, plain, tags, dict, idx,
    Int.not_lt.mpr fits.stored, Int.not_lt.mpr fits.expanded, s]

theorem readColumnFor_complete {index : Nat}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some column)
    (witness : Column limits.column.framing group column span .uncompressed expected layout binding)
    (fits : ColumnFits limits.column snapshot.bytes group column span) :
    FlatColumn.readColumnFor .uncompressed binding limits.column policy
      (decodeInt32 limits layout) index = .ok expected := by
  obtain ⟨frames, pages, wire, slots, order⟩ := column_pages witness
  obtain ⟨_, ⟨_, _, _, codec, _⟩, len, _⟩ := witness.facts
  let failure := fun (e : Page.Frame × Nat) =>
    FlatColumn.Error.page (ε := FlatScan.AdapterError) index binding.columnOrdinal name e.2 e.1.header.start
  have rows : pages.flatten.length = group.numRows.toNat := order ▸ len
  obtain ⟨admitted, count, decoded⟩ := walk codec binding.leafRepetition wire.2.2.2 slots
    (fits.pages frames wire) (rows.symm ▸ fits.rows) failure 0
  dsimp only [failure, Except.mapError] at admitted decoded
  simp only [FlatColumn.readColumnFor, atGroup, atColumn, Nat.not_lt.mpr fits.rows, ↓reduceIte,
    locate_ok witness fits, Page.HeaderWire.readChunk_wire wire, Except.mapError, bind, Except.bind,
    admitted, count, rows, ne_eq, not_true_eq_false, decoded, order, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column
