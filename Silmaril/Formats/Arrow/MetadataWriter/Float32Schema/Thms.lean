module

public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema.Schema
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema.Record
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema.Fixture

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.Float32Schema

/-- Reinterpretation preserves all 32 bits, including signaling NaNs and signed zeros. -/
theorem bits_roundtrip (word : UInt32) : word.toInt32.toUInt32 = word := rfl

/-- The padded V5 metadata has its precomputed positive, aligned extent. -/
theorem metadata_extent (fs : List Declaration) :
    (metadata fs).wf = true ∧ (metadata fs).len = schemaSize fs ∧
      0 < schemaSize fs ∧ schemaSize fs % 8 = 0 :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.metadata_extent fs

/-- Read actual SINGLE fields from the original metadata slice. -/
theorem read_metadata {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs) :
    readMetadata l ((metadata fs).slice 0 (schemaSize fs)) = .ok fs :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.read_metadata h

theorem header_wf (fs : List Declaration) : (header fs).wf = true :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.header_wf fs

/-- Reading the first frame preserves names and nullability in order, even with a suffix. -/
theorem read_schema_at {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs)
    {input : KBytes} (valid : input.wf = true) (w : StreamWriter.Window (header fs) input 0) :
    readSchema l input = .ok (fs, 8 + schemaSize fs) :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.read_schema_at h valid w

/-- Field and byte bounds suffice for checked emission, including metadata readback. -/
theorem emit_schema {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs) :
    emitSchema l fs = .ok (header fs) :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.emit_schema h

/-- Bind the physical carrier to the actual SINGLE declarations before reading any record. -/
theorem bind_schema {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs)
    {input : KBytes} (valid : input.wf = true) (w : StreamWriter.Window (header fs) input 0) :
    ∃ b, bindSchema l input = .ok b ∧ b.fields = fs ∧ b.next = 8 + schemaSize fs :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.bind_schema h valid w

variable {rows : Nat} {cs : List Words} {l : ObservationLimits}

/-- The checked physical writer emits the raw-word pieces, node and nullability. -/
theorem column_bits (c : Words) :
    c.column.values.emit = c.parts ∧ c.column.node = c.node ∧ c.column.field = carrier c.field :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.column_bits c

/-- An unset validity bit distinguishes null from a present all-zero word. -/
theorem slot_bits (c : Words) (i : Nat) (hi : i < c.slots.length) :
    Body.validAt (Writer.emitBitmap c.slots) i = some c.slots[i].isSome ∧
    (Writer.emitWords 4 (c.slots.map fun x => (x.getD 0).toNat)).readLE (4 * i) 4 =
      some (c.slots[i].getD 0).toNat :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.slot_bits c i hi

/-- Bitmaps and values start on eight-byte boundaries. Their lengths exclude padding. -/
theorem buffers_at (h : Shape rows cs) (i : Nat) (hi : i < cs.length) :
    let base := i * extent rows
    let v := (rows + 7) / 8
    let bs := (packed cs).1
    bs[2 * i]? = some ⟨base, v⟩ ∧ bs[2 * i + 1]? = some ⟨base + v + Writer.padding v, 4 * rows⟩ ∧
      base % 8 = 0 ∧ (base + v + Writer.padding v) % 8 = 0 :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.buffers_at h i hi

/-- Each descriptor selects the exact unpadded bytes of its piece in order. -/
theorem packed_exact (cs : List Words) :
    Writer.PackedWire (packed cs).2.toList 0 (cs.flatMap Words.parts) (packed cs).1 :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.packed_exact cs

theorem frame_wf (shape : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    (frame rows cs).wf = true :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.frame_wf shape caps

/-- One complete checked record with exactly the bound fields. Zero rows still emit metadata. -/
theorem emit_record {input : KBytes} (b : Binding l.ipc input) (matchFields : cs.map Words.field = b.fields)
    (shape : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    emitRecord l b rows cs = .ok (frame rows cs) ∧
      (frame rows cs).len = 8 + (104 + 48 * cs.length) + cs.length * extent rows :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.emit_record b matchFields shape caps

/-- One step of the native batch loop under an actual SINGLE binding.
The continuation starts after this record and retains the exact batch. -/
theorem read_record_at {input : KBytes} (b : Binding l.ipc input)
    (matchFields : cs.map Words.field = b.fields) (shape : Shape rows cs) (caps : RecordBounds l cs.length rows)
    {start : Nat} (w : StreamWriter.Window (frame rows cs) input start) (aligned : start % 8 = 0) :
    let next := start + (frame rows cs).len
    next % 8 = 0 ∧ (observe rows cs).length = rows ∧
    ∃ f : BatchFrame (b.fields.map carrier), f.metadata.rowCount = rows ∧
      decode l b f = .ok (observe rows cs) ∧
      ∀ fuel reversed, Stream.readBatches l.ipc input (b.fields.map carrier) (fuel + 1) start reversed =
        Stream.readBatches l.ipc input (b.fields.map carrier) fuel next (f :: reversed) :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.read_record_at b matchFields shape caps w aligned

/-- One bound schema and one checked record are readable to exact EOS. -/
theorem one_record (sch : SchemaBounds l.ipc (cs.map Words.field))
    (shape : Shape rows cs) (caps : RecordBounds l cs.length rows) (fuel : 0 < l.ipc.batches) :
    let fs := cs.map Words.field
    let wire := header fs ++ (frame rows cs ++ StreamWriter.eos)
    emitSchema l.ipc fs = .ok (header fs) ∧
    ∃ b : Binding l.ipc wire, bindSchema l.ipc wire = .ok b ∧ b.fields = fs ∧
      emitRecord l b rows cs = .ok (frame rows cs) ∧
      ∃ f, Stream.readBatches l.ipc wire (b.fields.map carrier) l.ipc.batches b.next [] = .ok [f] ∧
        f.metadata.rowCount = rows ∧ decode l b f = .ok (observe rows cs) :=
  Proofs.Formats.Arrow.MetadataWriter.Float32Schema.one_record sch shape caps fuel

end Silmaril.Formats.Arrow.MetadataWriter.Float32Schema
