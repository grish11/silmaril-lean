module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Carrier
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Float64Schema.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered V2Double.Ipc.Record
open Arrow.MetadataWriter
open Arrow.StreamWriter (Window eos)
open Arrow.RecursiveSchema hiding Schema Limits Error

variable {s : V2Double.Schema} {l : Budget} (g : Scan.Columns s V2Double.Cell)

public theorem read_record_at (h : Required g) (cap : V2Int64.Ipc.Record.RecordBounds l s.width g.rowCount)
    {input : KBytes} (b : Float64Schema.Binding l.schema.ipc input) (decl : b.fields = fields s)
    {start : Nat} (wf : input.wf = true) (align : start % 8 = 0) (w : Window (frame g) input start) :
    ∃ f, Batch.readFrame l (carrier b) input start = .ok f ∧
      Binary.Stream.observer.decode f = .ok (V2Int64.Ipc.batch (signed g)) ∧
      f.next = start + (frame g).len ∧ f.next % 8 = 0 := by
  rw [carrier_eq b decl]
  exact V2Int64.Ipc.Record.read_record_at (signed g) (required g h) cap wf align w

public theorem read_wire (h : Required g) (cap : Bounds l s g.rowCount) :
    read l (wire g) = .ok (expected g ((wire g).len - 8)) := by
  let head := Float64Schema.header (fields s)
  have wfFrame := (Arrow.StreamWriter.emitFrame_exact
    (V2Int64.Ipc.Record.frame_record (signed g) (required g h) cap.record).1).1
  have wf : (wire g).wf = true :=
    KBytes.wf_append (Float64Schema.header_wf _) (KBytes.wf_append wfFrame rfl)
  obtain ⟨b, bound, decl, beginAt⟩ := Float64Schema.bind_schema cap.schema wf (.left .self (frame g ++ eos))
  obtain ⟨_, size, _, aligned⟩ := Float64Schema.metadata_extent (fields s)
  have len : head.len = 8 + Float64Schema.schemaSize (fields s) := congrArg (8 + ·) size
  have first : b.next = head.len := beginAt.trans len.symm
  have region : Window (frame g) (wire g) b.next := by
    rw [first]
    exact .right head (.left .self eos)
  obtain ⟨f, got, decoded, advance, align⟩ := read_record_at g h cap.record b decl wf (by omega) region
  have last : f.next + 8 = (wire g).len := by
    change f.next + 8 = head.len + ((frame g).len + 8)
    omega
  have tail : Window eos (wire g) f.next := by
    rw [advance, first]
    exact .right head (.right (frame g) .self)
  have stop := tail.readEnvelope_at align rfl (Arrow.StreamWriter.read_eos l.schema.ipc)
  have fuel : l.schema.ipc.batches ≠ 0 := Nat.ne_of_gt cap.batches
  simp only [V2Double.Ipc.Record.read, bound, Except.mapError, bind, Except.bind, fuel, ↓reduceIte, got, decoded,
    recover_rows, stop, ne_eq, not_true_eq_false, pure, Except.pure, decl, expected, ← last,
    Nat.add_sub_cancel]
  rfl

public theorem emit_wire (h : Required g) (cap : Bounds l s g.rowCount) :
    emit l g = .ok (wire g) := by
  obtain ⟨b, bound, decl, _⟩ := Float64Schema.bind_schema cap.schema (Float64Schema.header_wf _) .self
  have data : Binary.Stream.Writer.serializeBatch l (carrier b) (V2Int64.Ipc.batch (signed g)) =
      .ok (frame g) := by
    rw [carrier_eq b decl]
    exact V2Int64.Ipc.Record.serialize_record (signed g) (required g h) cap.record
  have back := read_wire g h cap
  unfold wire at back
  simp only [V2Double.Ipc.Record.emit, Nat.ne_of_gt cap.batches, ↓reduceIte, Float64Schema.emit_schema cap.schema, bound,
    data, back, Except.mapError, bind, Except.bind, pure, Except.pure, wire]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record
