module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Sizes
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup (Limits)
open Page.HeaderWire (ChunkFrames)

variable {k : Kind} {xs : List (Option (Value k))} {codec : ChunkCodec} {source : Bytes} {f : Page.Frame}

/-- PageHeader fields 2 and 3 exclude the header. Each includes the
same raw levels and exactly one suffix under the resolved V2 flag. -/
theorem Slots.sizes (w : Slots codec source f k xs) :
    ∃ (i : Page.DataV2) (ds stored raw : List UInt8),
      f.value.kind = .dataV2 i ∧ i.repetitionBytes = 0 ∧ ds.length = levels f ∧
      (FlatColumn.frameBody source f).toList = ds ++ stored ∧
      PageBody.CodecSlice (ScalarPage.v2Codec codec.profile.id (some i.isCompressed))
        stored.length raw.length stored raw ∧ Values k raw xs ∧
      f.value.compressedSize = ds.length + stored.length ∧
      f.value.uncompressedSize = ds.length + raw.length ∧ raw.length = values k xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.page_sizes w

variable {fs : List Page.Frame} {span : Footer.Span} {footerStart : Nat} {m : Footer.ColumnMetadata}
  {framing : Page.Limits}

/-- The stored footer total follows from the checked span and contiguous frames. -/
theorem Sizes.stored_total (atSpan : Page.columnSpan footerStart m = some span)
    (w : ChunkFrames framing source span fs) : m.totalCompressedSize = (storedChunkBytes fs : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.stored_total atSpan w

/-- Any independent framing of this chunk gives the same test for field 6. -/
theorem Sizes.expanded_iff (atSpan : Page.columnSpan footerStart m = some span)
    (w : ChunkFrames framing source span fs) :
    ExactExpanded framing source footerStart m ↔ m.totalUncompressedSize = (rawChunkBytes fs : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.expanded_iff atSpan w

variable {limits : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk}

/-- Both totals count the original headers and levels once. The expanded
suffix size can be computed from the ordered slots after flattening. -/
theorem Column.parts (w : Column limits source footerStart g c k xs)
    (atSpan : Page.columnSpan footerStart c.metadata = some span)
    (framed : ChunkFrames limits.column.framing source span fs) :
    storedChunkBytes fs = overhead fs + encoded fs ∧ rawChunkBytes fs = overhead fs + values k xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.column_parts w atSpan framed

/-- Equivalently, check field 6 against the header and level extents
plus the size of the independently witnessed PLAIN column. -/
theorem Column.exact_iff (w : Column limits source footerStart g c k xs)
    (atSpan : Page.columnSpan footerStart c.metadata = some span)
    (framed : ChunkFrames limits.column.framing source span fs) :
    ExactExpanded limits.column.framing source footerStart c.metadata ↔
      c.metadata.totalUncompressedSize = ((overhead fs + values k xs : Nat) : Int) := by
  rw [expanded_iff atSpan framed, (w.parts atSpan framed).2]

/-- The independent equality transfers the declared chunk cap to the
actual expanded extent, including the original page headers. -/
theorem Column.accounting (w : Column limits source footerStart g c k xs)
    (atSpan : Page.columnSpan footerStart c.metadata = some span)
    (framed : ChunkFrames limits.column.framing source span fs)
    (eq : ExactExpanded limits.column.framing source footerStart c.metadata) :
    Accounting limits.column.maxChunkBytes c.metadata fs k xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.column_accounting w atSpan framed eq

/-- At fixed limits the size restriction depends only on the original
file bytes. A different footer or column witness cannot change it. -/
theorem File.exactSizes_congr (a b : File limits) (bytes : a.bytes = b.bytes) :
    a.ExactSizes ↔ b.ExactSizes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.exactSizes_congr a b bytes

/-- Accounting at every group and source position, including unselected leaves. -/
theorem File.accounted (file : File limits) (sizes : file.ExactSizes) : file.Accounted :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.accounted file sizes

open Silmaril.Relational
open Ordered.V2Plain.Binary (batch)
open Ordered.V2Plain.Binary.Writer (Bounds)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

/-- Under the additional column-size rule the ordered reader still
recovers the same table. The direct native writer preserves each group
under any positional projection through strict EOS. -/
theorem File.accounted_ipc (file : File limits) (sizes : file.ExactSizes) (q : Scan.Projection file.schema)
    {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} (caps : Bounds ipc q file.groups) :
    let bytes := Ordered.V2Plain.Binary.Writer.wire q file.groups
    let fields := Ordered.V2Plain.Binary.schema q
    let batches := file.groups.map (batch q)
    file.Accounted ∧ Ordered.Codec.readFile limits file.bytes = .ok file.denote ∧
      emit ipc fields batches = .ok bytes ∧ Readback ipc fields batches bytes := by
  obtain ⟨_, _, _, _, _, _, _, recovered⟩ := file.readGroups_emit q caps
  exact ⟨file.accounted sizes, file.readFile_complete, file.emit_ipc q caps, recovered⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
