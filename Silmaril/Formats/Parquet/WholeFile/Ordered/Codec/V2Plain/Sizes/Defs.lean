module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Silmaril.Relational
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup (Limits)

namespace Sizes

/-- V2 stores both level sections outside the compressed suffix.
Repetition length is zero in this flat profile. -/
def levels (f : Page.Frame) : Nat :=
  match f.value.kind with
  | .dataV2 i => i.repetitionBytes + i.definitionBytes
  | _ => 0

/-- The original Compact header and level bytes occur once in each total. -/
def overhead (fs : List Page.Frame) : Nat :=
  (fs.map fun f => f.header.stop - f.header.start + levels f).sum

def encoded (fs : List Page.Frame) : Nat :=
  (fs.map fun f => f.value.compressedSize - levels f).sum

/-- Expanded PLAIN suffix size. Nulls consume no bytes. Present Binary
values consume a four-byte length word even when the payload is empty. -/
def values : (k : Kind) → List (Option (Value k)) → Nat
  | .int32 _, xs => 4 * (xs.filterMap id).length
  | .byteArray _, xs => Plain.ByteArray.encodedSize (xs.filterMap id)

/-- ColumnMetaData field 6 includes the original headers. Frame witnesses
are bound to the source bytes and the span determined by field 7. -/
def ExactExpanded (limits : Page.Limits) (source : Bytes) (footerStart : Nat) (m : Footer.ColumnMetadata) : Prop :=
  ∃ span fs, Page.columnSpan footerStart m = some span ∧
    Page.HeaderWire.ChunkFrames limits source span fs ∧ m.totalUncompressedSize = (rawChunkBytes fs : Int)

/-- Both signed footer totals agree with the actual framed bytes and
the independently witnessed slots, within the per-chunk budget. -/
structure Accounting (cap : Nat) (m : Footer.ColumnMetadata) (fs : List Page.Frame)
    (k : Kind) (xs : List (Option (Value k))) : Prop where
  stored : m.totalCompressedSize = (storedChunkBytes fs : Int)
  expanded : m.totalUncompressedSize = (rawChunkBytes fs : Int)
  storedParts : storedChunkBytes fs = overhead fs + encoded fs
  expandedParts : rawChunkBytes fs = overhead fs + values k xs
  storedCap : storedChunkBytes fs ≤ cap
  expandedCap : rawChunkBytes fs ≤ cap

end Sizes

variable {limits : Limits}

/-- An additional wire restriction on every chunk, even unrequested leaves. -/
def File.ExactSizes (file : File limits) : Prop :=
  ∀ g ∈ file.metadata.rowGroups, ∀ c ∈ g.columns,
    Sizes.ExactExpanded limits.column.framing file.bytes file.footer.start c.metadata

/-- Accounting at the original footer and leaf ordinals, before projection. -/
def File.Accounted (file : File limits) : Prop :=
  List.Forall₂ (fun g cols => ∀ i : Fin file.schema.width, ∃ c span fs,
    g.columns[i.val]? = some c ∧ Page.columnSpan file.footer.start c.metadata = some span ∧
    Page.readChunk limits.column.framing file.bytes span = .ok fs ∧
    Sizes.Accounting limits.column.maxChunkBytes c.metadata fs (file.schema.kind i).2 (cols.values i))
    file.metadata.rowGroups file.groups

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
