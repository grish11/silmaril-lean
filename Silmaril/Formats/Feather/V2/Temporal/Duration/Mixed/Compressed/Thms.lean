module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Record
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Envelope

/-! Bounded little-endian IPC V5 records with all fields nullable.
The [compression table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs)
must be present. The shared dictionary-free profile admits at most one
independent LZ4 block or a bounded ZSTD block chain per framed buffer. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed

open Arrow hiding Limits
open Date64.Mixed.Compressed (Codec Limits Expansion readCodec)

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
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.codec w

variable {len prior : Nat} {out : Mixed.Result}

/-- With only the stored metadata witnessed, success recovers the exact
physical extent and independent expansion of the buffers actually read. -/
theorem expansion_of_read (w : StoredAt limits sch msg len)
    (h : readRecord limits sch msg body prior = .ok out) :
    len = body.len ∧ BodyCompression.Internal.compactSource 32 body = true ∧
      ∃ parts n, Expansion limits body w.batch.buffers w.codec parts n ∧
        readPacked limits.observation w.fields w.batch parts = .ok out :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.expansion_of_read w h

/-- Each descriptor is empty, a signed −1 bypass or a nonnegative
little-endian length. No expansion or column evidence is required. -/
theorem prefix_of_read (w : StoredAt limits sch msg len) {d : Buffer}
    (mem : d ∈ w.batch.buffers) (h : readRecord limits sch msg body prior = .ok out) :
    ∃ p, BodyCompression.LengthPrefix.Wire body d p :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.prefix_of_read w mem h

/-- A negative word other than −1 in a nonempty descriptor invalidates
the record independently of the logical fields and validity masks. -/
theorem invalid_prefix (w : StoredAt limits sch msg len) {d : Buffer} {word : Nat}
    (mem : d ∈ w.batch.buffers) (nonempty : d.length ≠ 0)
    (raw : body.readLE d.offset 8 = some word) (negative : 2^63 ≤ word) (bad : word ≠ 2^64 - 1) :
    ¬ ∃ y, readRecord limits sch msg body prior = .ok y :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.invalid_prefix w mem nonempty raw negative bad

variable (w : RecordAt limits sch msg body)

/-- Read the original nodes and expanded slots in schema order.
The observation is shared with the uncompressed mixed Duration reader. -/
theorem read_iff (prior : Nat) (out : Mixed.Result) :
    readRecord limits sch msg body prior = .ok out ↔ Fits w prior ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.read_iff w prior out

/-- Under independent physical and expansion bounds, require the
representation and observation limits, Time range and whole DATE64 days.
All signed Duration counts are admissible. Masked words still occupy storage. -/
theorem accepted_iff (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔ Fits w prior ∧ ∀ x ∈ w.values, Mixed.Valid x :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.accepted_iff w prior

end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed
