module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Defs
public import Silmaril.Formats.Arrow.MetadataWriter.Float64Schema.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Carrier
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Read

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record

open Silmaril.Relational
open Arrow.MetadataWriter
open Arrow.StreamWriter (Window)
open Arrow.RecursiveSchema hiding Schema Limits Error
open V2Int64.Ipc.Record (columns record Column extent metadataSize)

variable {s : V2Double.Schema} (g : Scan.Columns s V2Double.Cell)

/-- Reinterpretation is the identity on all binary64 words, including signaling NaNs. -/
theorem bits_roundtrip (w : UInt64) : w.toInt64.toUInt64 = w := rfl

theorem field_at (i : Fin s.width) :
    (fields s)[i.val]? = some ⟨(s.kind i).1, (s.kind i).2 == .optional⟩ := by
  simp [fields]

/-- The checked DOUBLE declarations select the exact positional record layout. -/
theorem carrier_eq {l : Arrow.Limits} {input : KBytes} (b : Float64Schema.Binding l input)
    (h : b.fields = fields s) : carrier b = V2Int64.Ipc.schema s :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.carrier_eq b h

/-- Signed reinterpretation preserves required slots. -/
theorem required (h : Required g) : V2Int64.Ipc.Record.RequiredSlots (signed g) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.required g h

/-- The original unsigned slots determine the physical pieces and node. -/
theorem column_bits (i : Fin s.width) :
    let c := (columns (signed g))[i.val]'(by simp [columns])
    c.pieces = pieces (g.values i) ∧
      c.node = ⟨g.rowCount, (g.values i).countP Option.isNone⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.column_bits g i

/-- Validity distinguishes a present positive zero from a null placeholder. -/
theorem slot_bits (xs : List Slot) (i : Nat) (hi : i < xs.length) :
    Arrow.Body.validAt (Arrow.Writer.emitBitmap xs) i = some xs[i].isSome ∧
      (Arrow.Writer.emitWords 8 (xs.map fun x => (x.getD 0).toNat)).readLE (8 * i) 8 =
        some (xs[i].getD 0).toNat :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.slot_bits xs i hi

/-- Each ordered buffer descriptor selects exactly its unpadded piece. -/
theorem packed_exact :
    let cs := columns (signed g)
    let r := record g.rowCount cs
    Arrow.Writer.PackedWire r.body.toList 0 (cs.flatMap Column.pieces) r.metadata.buffers :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.packed_exact g

/-- Unsigned reinterpretation recovers every nullable word in row and field order. -/
theorem recover_rows :
    (V2Int64.Ipc.batch (signed g)).rows.mapM (List.mapM recover) = .ok (observe g) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.recover_rows g

variable {l : Budget}

/-- Decode one emitted record at any aligned cursor under a checked DOUBLE binding. -/
theorem read_record_at (h : Required g) (cap : V2Int64.Ipc.Record.RecordBounds l s.width g.rowCount)
    {input : KBytes} (b : Float64Schema.Binding l.schema.ipc input) (decl : b.fields = fields s)
    {start : Nat} (wf : input.wf = true) (align : start % 8 = 0) (w : Window (frame g) input start) :
    ∃ f, Batch.readFrame l (carrier b) input start = .ok f ∧
      Binary.Stream.observer.decode f = .ok (V2Int64.Ipc.batch (signed g)) ∧
      f.next = start + (frame g).len ∧ f.next % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.read_record_at g h cap b decl wf align w

/-- The native reader sees exactly one record, then EOS at the final eight bytes. -/
theorem read_wire (h : Required g) (cap : Bounds l s g.rowCount) :
    read l (wire g) = .ok (expected g ((wire g).len - 8)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.read_wire g h cap

/-- Numeric bounds and required-slot presence suffice for the checked writer. -/
theorem emit_wire (h : Required g) (cap : Bounds l s g.rowCount) :
    emit l g = .ok (wire g) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.emit_wire g h cap

/-- All validity and values buffers begin on eight-byte boundaries. -/
theorem buffers_at (i : Fin s.width) :
    let bs := (record g.rowCount (columns (signed g))).metadata.buffers
    let base := i.val * extent g.rowCount
    let v := (g.rowCount + 7) / 8
    let values := base + Batch.Writer.padded v
    bs[2 * i.val]? = some ⟨base, v⟩ ∧ bs[2 * i.val + 1]? = some ⟨values, 8 * g.rowCount⟩ ∧
      base % 8 = 0 ∧ values % 8 = 0 :=
  V2Int64.Ipc.Record.buffers_at (signed g) i

/-- The two modern envelopes and EOS contribute 24 bytes in all. -/
theorem wire_length (h : Required g) (cap : Bounds l s g.rowCount) :
    (wire g).len = 8 + Float64Schema.schemaSize (fields s) +
      (8 + metadataSize s.width + s.width * extent g.rowCount + 8) := by
  change 8 + (Float64Schema.metadata _).len + ((V2Int64.Ipc.Record.frame (signed g)).len + 8) = _
  rw [(Float64Schema.metadata_extent _).2.1, (V2Int64.Ipc.Record.frame_record _ (required g h) cap.record).2]
  rfl

/-- An original group under either root policy supplies all required slots.
Layout certification is independent. This stream contains just the selected group. -/
theorem file_group {src : V2Double.Limits} {r : Root} (f : File src r)
    (j : Fin f.groups.length) (cap : Bounds l f.schema f.groups[j.val].rowCount) :
    let group := f.groups[j.val]
    readAll src f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      emit l group = .ok (wire group) ∧ read l (wire group) = .ok (expected group ((wire group).len - 8)) := by
  have h := f.required _ (List.getElem_mem j.isLt)
  exact ⟨f.readAll_eos.1, emit_wire _ h cap, read_wire _ h cap⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record
