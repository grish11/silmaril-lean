module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Page
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Chunk
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Group

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical

open Silmaril.Relational RecursiveSchema
open ListPath.Chunk (State)
open Tree.Physical.Rows.Events.ToIpc (ipcValue)

variable {layout : FlatColumn.Layout} {source : Bytes} {f : Page.Frame}

/-- The opaque reader preserves the witnessed levels and slots, including a
present zero-length payload. The V2 boundary closes the ancestry cursor. -/
theorem binaryPage {limits : Int32ByteArrayGroup.Limits} {caps : RecursiveSchema.ByteArray.Limits}
    {plan : Repeated.PlainLeaf.Plan} {xs : List (Option Bytes)} {start : State} {remaining ceiling : Nat}
    (rep : plan.maxRepetition = 0) (defn : plan.maxDefinition = layout.levels.maxDefinition)
    (wire : PageSlots limits source f (.byteArray layout) xs)
    (within : Page.Checksum.PayloadWithin source f) (bounds : PageBounds caps.chunk.toLimits f)
    (total : (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs).length ≤ caps.values.totalBytes)
    (values : limits.maxValueBytes ≤ caps.values.valueBytes)
    (room : xs.length ≤ remaining) (rows : start.rows + xs.length ≤ ceiling) :
    ∃ spans, Repeated.PlainLeaf.Chunk.decodePage (Plain.ByteArray.decode caps.values) caps.chunk plan
      source f start remaining ceiling = .ok ⟨.ofV2 spans, List.replicate xs.length 0,
        xs.map (definition layout), xs, ⟨start.slots + xs.length, start.rows + xs.length, 0⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.binaryPage
    rep defn wire within bounds total values room rows

/-- The signed reader recovers the same flat levels and every PLAIN word. -/
theorem signedPage {limits : Int32ByteArrayGroup.Limits} {caps : ListPath.Chunk.Limits}
    {plan : ListPath.Shape} {xs : List (Option Int32)} {start : State} {remaining ceiling : Nat}
    (kind : plan.leaf.2 = .int32) (rep : plan.repetitions = 0)
    (defn : plan.definitions = layout.levels.maxDefinition)
    (wire : PageSlots limits source f (.int32 layout) xs)
    (within : Page.Checksum.PayloadWithin source f) (bounds : PageBounds caps.toLimits f)
    (room : xs.length ≤ remaining) (rows : start.rows + xs.length ≤ ceiling) :
    ∃ spans, ListPath.Chunk.decodeDataPage caps plan (ListPath.Chunk.wrappers plan) source f start remaining ceiling =
      .ok ⟨.ofV2 spans, xs.map (atom layout RecursiveSchema.Chunk.Word.int32),
        ⟨start.slots + xs.length, start.rows + xs.length, 0⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.signedPage
    kind rep defn wire within bounds room rows

variable {limits : Int32ByteArrayGroup.Limits} {snapshot : Snapshot.Checked}
  {width group column : Nat} {frames : List Page.Frame} {caps : Tree.Physical.Limits}

/-- The bound BYTE_ARRAY reader returns one observation per original frame,
in order, and exactly the physical atoms used by the tree join. -/
theorem binaryChunk {plan : Repeated.PlainLeaf.Plan}
    (c : RecursiveSchema.ByteArray.CarrierFor snapshot plan group column)
    (rep : plan.maxRepetition = 0) (defn : plan.maxDefinition = layout.levels.maxDefinition)
    (count : c.chunk.metadata.numValues = c.rowGroup.numRows)
    {pages : List (List (Option Bytes))}
    (framed : Page.HeaderWire.ChunkFrames caps.rows.chunk.framing snapshot.bytes c.span frames)
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f (.byteArray layout) xs) frames pages)
    (bounds : ChunkBounds caps c.chunk c.span frames)
    (total : ∀ xs ∈ pages, (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs).length ≤ caps.values.totalBytes)
    (values : limits.maxValueBytes ≤ caps.values.valueBytes)
    (len : pages.flatten.length = c.rowGroup.numRows.toNat) :
    ∃ out, RecursiveSchema.ByteArray.readFor caps.binary c = .ok out ∧ out.frames = frames ∧
      out.pages.map (·.decoded.values) = pages ∧
      out.pages.flatMap (fun p => Tree.Occurrences.Plain.atoms Tree.Physical.Rows.Payload.byteArray p.decoded) =
        pages.flatten.map (atom layout Tree.Physical.Rows.Payload.byteArray) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.binaryChunk
    c rep defn count framed wire bounds total values len

/-- The signed binding reads the original frames as PLAIN with no dictionary.
Its atom lists preserve page boundaries. -/
theorem signedChunk (c : Tree.SignedBinding snapshot width group column)
    (kind : c.plan.leaf.2 = .int32) (rep : c.plan.repetitions = 0)
    (defn : c.plan.definitions = layout.levels.maxDefinition)
    (codec : c.chunk.metadata.codec = 0) (plain : 8 ∉ c.chunk.metadata.encodings)
    (count : c.chunk.metadata.numValues = c.rowGroup.numRows)
    {pages : List (List (Option Int32))}
    (framed : Page.HeaderWire.ChunkFrames caps.rows.chunk.framing snapshot.bytes c.span frames)
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f (.int32 layout) xs) frames pages)
    (bounds : ChunkBounds caps c.chunk c.span frames)
    (len : pages.flatten.length = c.rowGroup.numRows.toNat) :
    ∃ out, c.read caps.rows.chunk = .ok out ∧ out.frames = frames ∧
      out.pages.map (·.decoded.atoms) = pages.map (List.map (atom layout RecursiveSchema.Chunk.Word.int32)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.signedChunk
    c kind rep defn codec plain count framed wire bounds len

variable {g : Footer.RowGroup} {leaf : Tree.LeafPlan Tree.Physical.Kind}
  {s : Scan.Schema String WholeFile.Kind} {cols : Scan.Columns s WholeFile.Value}

/-- A matching bound physical carrier reads the independent group column at
its original footer ordinal. No page or chunk success is assumed. -/
theorem read_column (i : Fin s.width) (carrier : Tree.Physical.Carrier snapshot width group column leaf)
    (ordinal : column = i.val) (matching : Matches leaf (s.kind i))
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ColumnBounds limits caps snapshot g column) :
    ∃ out, carrier.read caps = .ok out ∧ Tree.Physical.Rows.originalAtoms carrier out =
      (cols.values i).map (atom (s.kind i).2.layout (payload (s.kind i).2)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.read_column
    i carrier ordinal matching groupAt wire bounds

/-- Reprojecting checked tree rows to physical atoms and applying the real
IPC leaf conversion gives each independent Binary batch column, even
when the request repeats or reorders source ordinals. Tree row assembly
is conditional on a checked group. This is a column observation only. -/
theorem project_group {sl : Snapshot.Limits} {compiled : Tree.Physical.Compiled sl snapshot}
    (result : Tree.Physical.Rows.Checked compiled caps group) (q : Scan.Projection s)
    (width : compiled.leaves.size = s.width)
    (matching : ∀ i : Fin s.width, ∀ leaf, compiled.leaves[i.val]? = some leaf → Matches leaf (s.kind i))
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, ColumnBounds limits caps snapshot g i.val) :
    result.observation.rowCount = (Binary.batch q cols).rowCount ∧
      ∃ columns, Tree.Rows.Projection.traceFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths compiled)
        s.width sl.maxSchemaDepth compiled.schema.fields result.observation.rows = some columns ∧
        ∀ j : Fin q.width, ∃ atoms, columns[(q.index j).val]? = some atoms ∧
          atoms = (cols.values (q.index j)).map (atom (s.kind (q.index j)).2.layout (payload (s.kind (q.index j)).2)) ∧
          atoms.map (fun a => some (a.word.map fun v => ipcValue (.leaf v))) =
            (Binary.batch q cols).rows.map (·[j.val]?) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.project_group
    result q width matching groupAt wire bounds

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
