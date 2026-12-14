module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32

open Silmaril.Relational FlatColumn.Expanded
open FlatProjection.Events (Int32Projection)

/-- Independent file evidence. Every footer leaf contributes byte-bound
V2 PLAIN chunks, even if no output position requests that leaf. -/
structure File (limits : Snapshot.Limits) (framing : Page.Limits) where
  snapshot : Snapshot.Checked
  framed : Footer.Framed limits.footer.maxFooterBytes snapshot.bytes snapshot.footer
  wire : Footer.Wire.Int32MetadataWire
    ⟨Footer.fileBytes snapshot.bytes snapshot.footer.start snapshot.footer.stop,
      limits.footer.compact, limits.footer.varintMode⟩
    0 (Footer.footerLength snapshot.bytes) snapshot.metadata
  validated : Footer.FlatInt32Valid snapshot.footer.start limits.maxSchemaDepth snapshot.metadata
  names : List String
  leaves : OrderedInt32.Leaves snapshot names
  parts : List (List (OrderedInt32.Row names.length))
  ordered : OrderedInt32.Ordered framing leaves parts parts.flatten

variable {limits : Snapshot.Limits} {framing : Page.Limits} (file : File limits framing)

def File.schema : Scan.Schema String Kind :=
  ⟨file.names.length, fun i => (file.names[i.val], .int32 (file.leaves.layout i))⟩

/-- Forget physical evidence and batch boundaries, retaining the complete
footer schema and its ordered nullable rows. -/
def File.denote : Scan.Observation String Value := ⟨file.schema, file.parts.flatten⟩

/-- The image of the independently witnessed files under table denotation. -/
def valid (limits : Snapshot.Limits) (framing : Page.Limits) : FormatRelation (Scan.Observation String Value) :=
  FormatRelation.image File.denote (fun bytes (file : File limits framing) => file.snapshot.bytes = bytes)

namespace File

variable (q : Scan.Projection file.schema)

/-- Each requested position copies a binding at the original footer ordinal. -/
def selection : FlatProjection.Events.Checked :=
  ⟨file.snapshot, q.width, fun i =>
    .int32 file.names[(q.index i).val] (file.leaves.layout (q.index i)) (file.leaves.binding (q.index i))⟩

/-- Only requested chunks need codec 0 for the executable Arrow path. -/
def Uncompressed : Prop :=
  ∀ (i : Fin q.width) (j : Fin file.snapshot.metadata.rowGroups.length) c,
    file.snapshot.metadata.rowGroups[j.val].columns[(q.index i).val]? = some c → c.metadata.codec = 0

/-- Select byte witnesses from the whole-file relation without running a decoder. -/
def projection (raw : file.Uncompressed q) : Int32Projection (file.selection q) framing where
  name i := file.names[(q.index i).val]
  layout i := file.leaves.layout (q.index i)
  binding i := file.leaves.binding (q.index i)
  selected _ := rfl
  slots i j := (file.parts[j.val]'(file.ordered.groups.length_eq ▸ j.isLt)).map (· (q.index i))
  witness i j := by
    obtain ⟨cs, _, spans, _, cols⟩ := (file.ordered.group j).2
    obtain ⟨c, pos, col⟩ := cols (q.index i)
    have codec : cs (q.index i) = .uncompressed :=
      RequiredChunk.ChunkCodec.id_injective (col.facts.2.1.2.2.2.1.symm.trans (raw i j c pos))
    exact ⟨c, spans (q.index i), by erw [file.leaves.ordinal]; exact pos, codec ▸ col⟩

/-- Transpose the abstract projected rows of each footer group to native
INT32 columns. This observation depends only on schema, rows and boundaries. -/
def projectedStream : Arrow.MixedFlat.Timestamp.Stream where
  fields := List.ofFn fun i =>
    ⟨(q.schema.kind i).1, (q.schema.kind i).2.layout.repetition == .optional, .int32⟩
  batches := file.parts.map fun part =>
    let columns := AlignedColumns.ofRows (q.project (Value := Value) part)
    ⟨columns.rowCount, List.ofFn fun i => .int32 (columns.values i)⟩

end File
end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32
