module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Page
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Silmaril.Relational
open Int32ByteArrayGroup (Limits decodeByteArray)
open Int32ByteArrayGroup.V2Plain (PageFits)
open Plain.ByteArray.File (policy)
open FlatColumn (admitPage runPage pageSlots)

variable {limits : Limits} {source : Bytes} {f : Page.Frame} {codec : ChunkCodec}
  {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}

/-- The selected INT32 callback recovers the entire ordered page. -/
theorem run_int32 {xs : List (Option Int32)}
    (w : Slots codec source f (.int32 layout) xs) (fits : PageFits limits.column f.value)
    (crc : Checksum codec source f) (within : Page.Checksum.PayloadWithin source f)
    (rep : leaf.repetition = some layout.repetition) :
    admitPage (ε := FlatScan.AdapterError) codec.profile limits.column policy layout f.value = .ok () ∧
      xs.length = pageSlots f.value ∧
      runPage codec.profile limits.column (decodeInt32 limits layout codec) leaf metadata source f = .ok xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.run_int32 w fits crc within rep

/-- Opaque PLAIN values retain the original validity mask and all present octets. -/
theorem run_byteArray {xs : List (Option Bytes)}
    (w : Slots codec source f (.byteArray layout) xs) (fits : PageFits limits.column f.value)
    (crc : Checksum codec source f) (within : Page.Checksum.PayloadWithin source f)
    (rep : leaf.repetition = some layout.repetition) (pin : metadata.codec = codec.profile.id)
    (cap : ∀ x ∈ xs.filterMap id, x.length ≤ limits.maxValueBytes) :
    admitPage (ε := Plain.ByteArray.File.PageError) codec.profile limits.column policy layout f.value = .ok () ∧
      xs.length = pageSlots f.value ∧
      runPage codec.profile limits.column (decodeByteArray limits layout) leaf metadata source f = .ok xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.run_byteArray w fits crc within rep pin cap

variable {snapshot : Snapshot.Checked} {index : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}

/-- The footer selects the codec for this position. Both column passes succeed. -/
theorem readBound_complete {field : String × Kind} (b : FlatColumn.Binding snapshot (Ordered.selection field))
    {xs : List (Option (Value field.2))}
    (atGroup : snapshot.groupAt index = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [field.1]) (physical : c.metadata.physicalType = field.2.physical)
    (rows : xs.length = g.numRows.toNat) (w : Column limits snapshot.bytes snapshot.footer.start g c field.2 xs) :
    readBound limits index ⟨field, b⟩ = .ok xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.readBound_complete b atGroup atColumn path physical rows w

namespace File

/-- Before flattening, the actual group walk returns the independently
witnessed columns in footer order, at the checked schema. -/
theorem readGroups_complete (file : File limits) :
    ∃ (c : Ordered.Checked) (eq : file.schema = c.schema),
      Ordered.openFile limits file.bytes = .ok c ∧
      (List.range c.snapshot.groupCount).mapM (Ordered.Codec.readGroup c limits) = .ok (eq ▸ file.groups) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.readGroups_complete file

/-- Every footer group and every leaf participate in the independent
table. The reader returns the original schema and ordered rows. -/
theorem readFile_complete (file : File limits) : Codec.readFile limits file.bytes = .ok file.denote :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.readFile_complete file

/-- Inclusion in the existing per-chunk codec relation. -/
theorem valid (file : File limits) : Codec.valid file.bytes file.denote :=
  Codec.readFile_valid file.readFile_complete

/-- Required slots are present independently of codec choice and reader execution. -/
theorem required (file : File limits) (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups)
    (i : Fin file.schema.width) (req : (file.schema.kind i).2.layout = .required)
    (v : Option (Value (file.schema.kind i).2)) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.file_required file g mem i req v hv

/-- The actual table has the same positional Arrow observations as the
independent groups, including repeated and zero-width requests. -/
theorem projected (file : File limits) (q : Scan.Projection file.schema) :
    ∃ rows : Scan.Table file.schema Value, Codec.readFile limits file.bytes = .ok ⟨file.schema, rows⟩ ∧
      rows.map (Ordered.V2Plain.Binary.row q) =
        file.groups.flatMap (fun g => (Ordered.V2Plain.Binary.batch q g).rows) := by
  refine ⟨file.denote.rows, file.readFile_complete, ?_⟩
  simp [denote, Ordered.V2Plain.Binary.batch, List.flatMap, List.map_flatten, Function.comp_def]
  rfl

end File

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
