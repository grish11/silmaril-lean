module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.Record

/-! Bounded little-endian IPC V5 records with all fields nullable.
The [compression table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs)
must be present. The shared dictionary-free profile admits at most one
independent LZ4 block or a bounded ZSTD block chain per framed buffer. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed

open Arrow hiding Limits
open Date64.Mixed.Compressed (Codec Limits Expansion readCodec expand)

variable {limits : Limits} {sch msg body : KBytes} {c : Codec}

/-- Both compressed readers require compact source trees even for
independently witnessed bytes. Date64.Mixed.Compressed.expanded also
gives exact padding and the ordered byte windows. -/
theorem expand_iff {ds : List Buffer} {parts : List KBytes} {n : Nat}
    (w : Expansion limits body ds c parts n) (ys : List KBytes) :
    expand limits c body.len body ds = .ok ys ↔
      BodyCompression.Internal.compactSource 32 body = true ∧ ys = parts :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.expand_iff w ys

/-- A successful probe commits to the selected path, including errors. -/
theorem selected (h : readCodec limits.observation.ipc msg = .ok c) (prior : Nat) :
    readRecord limits sch msg body prior = readWith limits sch msg body prior c := by
  rw [readRecord, h]
  rfl

theorem rejected {e : Date64.Mixed.Compressed.Error} (h : readCodec limits.observation.ipc msg = .error e)
    (prior : Nat) : readRecord limits sch msg body prior = .error (.compression e) := by
  rw [readRecord, h]
  rfl

variable (w : RecordAt limits sch msg body)

/-- Omitted codec in a present table means LZ4. ZSTD requires tag 1. -/
theorem codec : readCodec limits.observation.ipc msg = .ok w.codec :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.codec w

/-- Read the original nodes and expanded slots in schema order.
The observation is shared with the uncompressed mixed Time reader. -/
theorem read_iff (prior : Nat) (out : Mixed.Result) :
    readRecord limits sch msg body prior = .ok out ↔ Fits w prior ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.read_iff w prior out

/-- Under independent physical and expansion bounds, require the
representation and observation limits, Time range and whole DATE64 days.
A masked word occupies storage without imposing a value constraint. -/
theorem accepted_iff (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔ Fits w prior ∧ ∀ x ∈ w.values, Mixed.Valid x :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.accepted_iff w prior

end Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed
