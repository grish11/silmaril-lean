module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.Record
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.Envelope
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.Precision

/-! Bounded little-endian IPC V5 records with all fields nullable.
The [compression table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs)
must be present. The shared dictionary-free profile admits at most one
independent LZ4 block or a bounded ZSTD block chain per framed buffer. -/

public section

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed

open Temporal
open Arrow hiding Limits
open Date64.Mixed.Compressed (Codec Limits Expansion readCodec expand)

variable {limits : Limits} {sch msg body : KBytes} {c : Codec}

/-- A successful probe commits to the selected path, including errors. -/
theorem selected (h : readCodec limits.observation.ipc msg = .ok c) (prior : Nat) :
    readRecord limits sch msg body prior = readWith limits sch msg body prior c := by
  rw [readRecord, h]
  rfl

theorem rejected {e : Date64.Mixed.Compressed.Error} (h : readCodec limits.observation.ipc msg = .error e)
    (prior : Nat) : readRecord limits sch msg body prior = .error (.compression e) := by
  rw [readRecord, h]
  rfl

/-- Omitted codec in a present table means LZ4. ZSTD requires tag 1. -/
theorem codec {len : Nat} (w : StoredAt limits sch msg len) : readCodec limits.observation.ipc msg = .ok w.codec :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.codec w

variable {len prior : Nat} {out : Mixed.Result}

/-- Before any column checks, recover every unpadded window in order,
the exact padded extent and the result on the unchanged nodes. The
last equality includes failures of the logical size or column checks. -/
theorem transport (w : StoredAt limits sch msg body.len) {parts : List KBytes} {n : Nat}
    (e : Expansion limits body w.batch.buffers w.codec parts n)
    (compact : BodyCompression.Internal.compactSource 32 body = true)
    (rows : prior + w.batch.rowCount ≤ limits.observation.totalRows)
    (cells : w.fields.length * (prior + w.batch.rowCount) ≤ limits.observation.totalCells) :
    let p := Writer.packBuffers 0 parts
    expand limits w.codec body.len body w.batch.buffers = .ok parts ∧
      p.2.wf = true ∧ p.2.len = n ∧ p.2.len % 8 = 0 ∧ BuffersFit p.2.len 0 p.1 ∧
      Writer.PackedWire p.2.toList 0 parts p.1 ∧
      readRecord limits sch msg body prior = (readPacked limits.observation w.fields w.batch parts).mapError .mixed :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.transport w e compact rows cells

/-- With only the stored metadata witnessed, success recovers the exact
physical extent and independent expansion of the buffers actually read. -/
theorem expansion_of_read (w : StoredAt limits sch msg len)
    (h : readRecord limits sch msg body prior = .ok out) :
    len = body.len ∧ BodyCompression.Internal.compactSource 32 body = true ∧
      ∃ parts n, Expansion limits body w.batch.buffers w.codec parts n ∧
        readPacked limits.observation w.fields w.batch parts = .ok out :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.expansion_of_read w h

/-- Each descriptor is empty, a signed −1 bypass or a nonnegative
little-endian length. No expansion or column evidence is required. -/
theorem prefix_of_read (w : StoredAt limits sch msg len) {d : Buffer}
    (mem : d ∈ w.batch.buffers) (h : readRecord limits sch msg body prior = .ok out) :
    ∃ p, BodyCompression.LengthPrefix.Wire body d p :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.prefix_of_read w mem h

/-- A negative word other than −1 in a nonempty descriptor invalidates
the record independently of the logical fields and validity masks. -/
theorem invalid_prefix (w : StoredAt limits sch msg len) {d : Buffer} {word : Nat}
    (mem : d ∈ w.batch.buffers) (nonempty : d.length ≠ 0)
    (raw : body.readLE d.offset 8 = some word) (negative : 2^63 ≤ word) (bad : word ≠ 2^64 - 1) :
    ¬ ∃ y, readRecord limits sch msg body prior = .ok y :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.invalid_prefix w mem nonempty raw negative bad

/-- Even a complete expansion cannot supply a missing byte of a
masked decimal word. Alignment padding is outside the descriptor. -/
theorem short_decimal (w : StoredAt limits sch msg body.len) {parts : List KBytes} {n : Nat}
    (e : Expansion limits body w.batch.buffers w.codec parts n)
    (a : MixedFlat.Assignment w.batch.rowCount (w.fields.map Mixed.Field.layout)
      w.batch.nodes [] (Writer.packBuffers 0 parts).1)
    {i : Nat} {name : String} {params : Parameters} {g : MixedFlat.Group w.batch.rowCount} {bm data : Buffer}
    (field : w.fields[i]? = some ⟨name, .decimal params⟩) (group : a.groups[i]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 16 * w.batch.rowCount) :
    ¬ ∃ y, readRecord limits sch msg body prior = .ok y :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.short_decimal w e a field group pair short

/-- Compression or physical failures propagate before any precision check. -/
theorem physical_error {e : Error} (h : readRecord limits sch msg body prior = .error e) :
    readChecked limits sch msg body prior = .error e :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.physical_error h

variable (w : RecordAt limits sch msg body)

/-- Read the original nodes and expanded slots in schema order.
The observation is shared with the uncompressed mixed Decimal128 reader. -/
theorem read_iff (prior : Nat) (out : Mixed.Result) :
    readRecord limits sch msg body prior = .ok out ↔ Within w prior ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.read_iff w prior out

/-- Under independent physical and expansion bounds, require the
representation and observation limits, Time range and whole DATE64 days.
Present decimal coefficients have no precision restriction on this path. -/
theorem accepted_iff (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔ Within w prior ∧ ∀ x ∈ w.values, Mixed.Valid x :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.accepted_iff w prior

/-- The logical result is unchanged. Check only present coefficients
against the declared precision, without rescaling or validator equivalence. -/
theorem checked_iff (prior : Nat) (out : Mixed.Result) :
    readChecked limits sch msg body prior = .ok out ↔ Within w prior ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns ∧ ∀ x ∈ w.values, Mixed.Fits x :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.checked_iff w prior out

/-- Keep companion validity and the mathematical digit bound separate. -/
theorem checked_accepted_iff (prior : Nat) :
    (∃ out, readChecked limits sch msg body prior = .ok out) ↔ Within w prior ∧
      (∀ x ∈ w.values, Mixed.Valid x) ∧ (∀ x ∈ w.values, Mixed.Fits x) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.checked_accepted_iff w prior

/-- Physical success and the first failing decimal ordinal follow
from the independent buffer and column witnesses. -/
theorem precision_error (cap : Within w prior) {cs : List Mixed.Column}
    (obs : List.Forall₂ Mixed.Observes w.values cs)
    {before tail : List Mixed.Raw} {x : Mixed.Raw} (split : w.values = before ++ x :: tail)
    (good : ∀ y ∈ before, Mixed.Fits y) (bad : ¬ Mixed.Fits x) :
    readRecord limits sch msg body prior = .ok ⟨w.fields, w.batch.rowCount, cs⟩ ∧
      readChecked limits sch msg body prior = .error (.precision before.length) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.precision_error w cap obs split good bad

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed
