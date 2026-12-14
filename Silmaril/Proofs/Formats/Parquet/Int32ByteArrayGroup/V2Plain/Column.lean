module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Parquet.FlatColumn.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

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

end Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column
