module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Defs
public import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Thms
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Packing
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Read
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Frame

public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record

open MetadataWriter.FixedSizeBinarySchema (Declaration)

variable {l : Limits} {cs : List Column} {ds : List Buffer} {body : KBytes}
  {bs : List UInt8} {n pos : Nat}

/-- Canonical packing preserves both the physical pieces and the independent cell masks. -/
theorem packed_record (shape : ∀ c ∈ cs, c.Shape n) :
    let (ds, body) := pack cs
    body.wf = true ∧ body.len = bodyExtent n cs ∧ BodyWire body.toList n 0 cs ds ∧
      PackedWire body.toList 0 (cs.flatMap Column.parts) ds :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.packed_record shape

/-- The adjacent descriptors are aligned and bounded, two per original field. -/
theorem geometry (wire : BodyWire bs n pos cs ds) (aligned : pos % 8 = 0) :
    pos ≤ bs.length ∧ bs.length % 8 = 0 ∧ ds.length = 2 * cs.length ∧
      (∀ c ∈ cs, c.Shape n) ∧ (∀ d ∈ ds, d.offset % 8 = 0 ∧ d.offset + d.length ≤ bs.length) :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.geometry wire aligned

/-- Field i determines node i and descriptors 2i and 2i + 1, including the masked strides. -/
theorem ordinal (w : BodyWire bs n pos cs ds) {i : Nat} {c : Column}
    (atColumn : cs[i]? = some c) :
    (cs.map Column.field)[i]? = some c.field ∧
    (cs.map Column.node)[i]? = some ⟨n, c.slots.countP Option.isNone⟩ ∧
    ∃ off k, (k = 0 ∨ k = (n + 7) / 8) ∧
      ds[2 * i]? = some ⟨off, k⟩ ∧ ds[2 * i + 1]? = some ⟨off + padded k, c.field.width * n⟩ ∧
      Cells c (octets bs off k) (octets bs (off + padded k) (c.field.width * n)) :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.ordinal w atColumn

/-- Any body with these octets is readable. Padding and masked bytes need not be zero. -/
theorem read_columns {body : KBytes} (wf : body.wf = true)
    (wire : BodyWire body.toList n pos cs ds) (aligned : pos % 8 = 0) :
    readColumns body n pos (cs.map Column.field) (cs.map Column.node) ds = some cs :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.read_columns wf wire aligned

/-- Numeric limits suffice for shared V5 framing of this physical body. -/
theorem frame_wire (wf : body.wf = true) (wire : BodyWire body.toList n 0 cs ds)
    (caps : Bounds l n cs.length body.len) :
    let part := frame n cs ds body
    StreamWriter.emitFrame l (message n cs ds body.len) body = .ok part ∧
      part.wf = true ∧ part.len = 8 + metadataSize cs.length + body.len ∧ part.len % 8 = 0 :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.frame_wire wf wire caps

/-- Recover exactly one native record from an original aligned window with shared V5 metadata. -/
theorem read_frame_at (wf : body.wf = true) (wire : BodyWire body.toList n 0 cs ds)
    (caps : Bounds l n cs.length body.len) {input : KBytes} {start : Nat}
    (valid : input.wf = true) (aligned : start % 8 = 0)
    (window : StreamWriter.Window (frame n cs ds body) input start) :
    readRecord l (cs.map Column.field) input start =
      .ok ⟨n, cs, start + (frame n cs ds body).len⟩ :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.read_frame_at wf wire caps valid aligned window

/-- Exact admission from positional shape and numeric bounds. -/
theorem emit_record_iff {fs : List Declaration} {bytes : KBytes} :
    emitRecord l fs n cs = .ok bytes ↔ cs.map Column.field = fs ∧
      (∀ c ∈ cs, c.Shape n) ∧ Bounds l n cs.length (bodyExtent n cs) ∧ bytes = canonical n cs :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.emit_record_iff

/-- Per-message envelope, metadata and padded body sizes. -/
theorem canonical_extent (shape : ∀ c ∈ cs, c.Shape n)
    (caps : Bounds l n cs.length (bodyExtent n cs)) :
    (canonical n cs).wf = true ∧ (canonical n cs).len = 8 + metadataSize cs.length + bodyExtent n cs ∧
      (canonical n cs).len % 8 = 0 :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.canonical_extent shape caps

open MetadataWriter.FixedSizeBinarySchema in
/-- Bind the actual tag-15 schema before reading the immediately following record. -/
theorem first_record {input : KBytes} (valid : input.wf = true)
    (schema : SchemaBounds l (cs.map Column.field))
    (head : StreamWriter.Window (header (cs.map Column.field)) input 0)
    (wf : body.wf = true) (wire : BodyWire body.toList n 0 cs ds)
    (caps : Bounds l n cs.length body.len)
    (atRecord : StreamWriter.Window (frame n cs ds body) input (8 + schemaSize (cs.map Column.field))) :
    ∃ b, bindSchema l input = .ok b ∧ b.fields = cs.map Column.field ∧
      b.next = 8 + schemaSize b.fields ∧
      readRecord l b.fields input b.next = .ok ⟨n, cs, b.next + (frame n cs ds body).len⟩ :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.first_record valid schema head wf wire caps atRecord

/-- At zero rows all positional nodes and descriptors remain, with a nonempty record frame. -/
theorem zero_record (shape : ∀ c ∈ cs, c.Shape 0) (caps : Bounds l 0 cs.length 0) :
    (pack cs).2.len = 0 ∧ (pack cs).1 = List.replicate (2 * cs.length) ⟨0, 0⟩ ∧
      cs.map Column.node = List.replicate cs.length ⟨0, 0⟩ ∧
      (canonical 0 cs).len = 8 + metadataSize cs.length ∧ canonical 0 cs ≠ StreamWriter.eos :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.zero_record shape caps

/-- Canonical record readback with the same finite bounds as the checked writer. -/
theorem read_record_at (shape : ∀ c ∈ cs, c.Shape n) (caps : Bounds l n cs.length (bodyExtent n cs))
    {input : KBytes} {start : Nat} (valid : input.wf = true) (aligned : start % 8 = 0)
    (atRecord : StreamWriter.Window (canonical n cs) input start) :
    readRecord l (cs.map Column.field) input start = .ok ⟨n, cs, start + (canonical n cs).len⟩ := by
  obtain ⟨wf, size, wire, _⟩ := packed_record shape
  exact read_frame_at wf wire (size.symm ▸ caps) valid aligned atRecord

/-- The end marker at a record cursor cannot supply even an empty record. -/
theorem missing_record (fs : List Declaration) :
    readRecord l fs StreamWriter.eos 0 = .error (.malformed .schemaOrder) := by
  have wf : StreamWriter.eos.wf = true := by decide
  simp [readRecord, wf, StreamWriter.read_eos, bind, Except.bind]
  rfl

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record
