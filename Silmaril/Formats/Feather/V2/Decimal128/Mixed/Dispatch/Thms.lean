module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Thms
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Block
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Read
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Precision

/-! Conditional exactness for mixed Decimal128 files with per-record
[IPC V5 compression](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs).
Decimal128 retains precision, signed scale and signed coefficients. Local source
and logical extent checks are separate from Time and DATE64 validity and the
observation budgets. No arbitrary parser-to-witness converse. -/

public section

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch

open Temporal
open Arrow hiding Limits
open Date64.Mixed.Dispatch (Limits Codec probe)

variable {limits : Limits} {input : KBytes} {ix : File.Index}
  {mode : File.Mode} {e : Entry} {b : FileBlock} {i : Nat} {es : List Entry}

/-- A successful probe commits even when the selected reader fails. -/
theorem selected {c : Codec} (h : probe limits.observation.ipc input b = .ok c) (prior : Nat) :
    readBlock limits input ix prior b = readWith limits input ix prior b c := by
  rw [readBlock, h]
  rfl

/-- A failed probe never enters a payload reader. -/
theorem probe_error {err : MixedDay.Dispatch.Error} (h : probe limits.observation.ipc input b = .error err)
    (prior : Nat) : readBlock limits input ix prior b = .error (.probe err) := by
  rw [readBlock, h]
  rfl

variable (w : File.IndexAt limits.observation.ipc input ix)

/-- Independent record metadata determines the probe on the original slice. -/
theorem codec (mem : e.block ∈ ix.blocks) (r : BlockAt limits w e) :
    probe limits.observation.ipc input e.block = .ok e.codec :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.codec w mem r

/-- Reusing the index binding preserves the delimited codec path, even on failure. -/
theorem compressed_eq (mem : b ∈ ix.blocks) (cap : b.bodyLength ≤ limits.observation.ipc.bodyBytes)
    (prior : Nat) (c : Date64.Mixed.Compressed.Codec) :
    readCompressed limits input ix prior b c =
      Compressed.readWith limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior c :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.compressed_eq w mem cap prior c

/-- Read one indexed extent, charging earlier rows without revisiting earlier payloads. -/
theorem block_iff (mem : e.block ∈ ix.blocks) (r : BlockAt limits w e) (prior : Nat) (y : Mixed.Result) :
    readBlock limits input ix prior e.block = .ok y ↔
      File.Budget limits.observation ix (prior + e.batch.rows) ∧
      LocalFits limits input e ∧ File.Observed .physical ix e.batch y :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.block_iff w mem r prior y

include w in
/-- A missing ordinal has no payload checks. An empty record is still present. -/
theorem absent_iff :
    readAt mode limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.absent_iff w

/-- Only the selected block needs a witness. Its row and cell budgets start at zero. -/
theorem indexed_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) (y : Mixed.Result) :
    readAt mode limits input i = .ok (some y) ↔ File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ File.Observed mode ix e.batch y :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.indexed_iff w pos r y

/-- Both modes validate present Time and DATE64 slots. Checked mode also requires
the strict digit bound for present decimal coefficients, without rescaling. -/
theorem indexed_accepted_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) :
    (∃ y, readAt mode limits input i = .ok (some y)) ↔ File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ e.batch.valid mode :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.indexed_accepted_iff w pos r

/-- Retain the exact schema, field positions, ordered slots and physical batch cuts. -/
theorem whole_iff (f : FileAt limits input ix es) (out : File.Table) :
    read mode limits input = .ok out ↔ File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ out.fields = ix.fields ∧
      List.Forall₂ (File.Observed mode ix) (es.map Entry.batch) out.batches :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.whole_iff f out

/-- Every record pays its local bounds. Rows and cells accumulate across codecs. -/
theorem whole_accepted_iff (f : FileAt limits input ix es) :
    (∃ out, read mode limits input = .ok out) ↔ File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ ∀ e ∈ es, e.batch.valid mode :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.whole_accepted_iff f

/-- Every fresh lookup agrees with the corresponding whole-file batch or its absence. -/
theorem read_indexed {out : File.Table}
    (h : read mode limits input = .ok out) :
    readAt mode limits input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.read_indexed h

/-- A nonempty descriptor with a negative prefix other than −1 defeats this
ordinal and the whole traversal. No expansion, column or other payload witness is needed. -/
theorem invalid_prefix (pos : ix.blocks[i]? = some b)
    (env : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (r : Mixed.Compressed.StoredAt limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b) b.bodyLength)
    {d : Buffer} {word : Nat} (mem : d ∈ r.batch.buffers) (nonempty : d.length ≠ 0)
    (raw : (DateFile.bodySlice input b).readLE d.offset 8 = some word)
    (negative : 2^63 ≤ word) (bad : word ≠ 2^64 - 1) :
    (¬ ∃ y, readAt mode limits input i = .ok y) ∧ (¬ ∃ out, read mode limits input = .ok out) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.invalid_prefix w pos env r mem nonempty raw negative bad

variable {j : Nat} {y : Mixed.Result}

/-- The physical lookup succeeds. Checked mode reports the first failing field. -/
theorem indexed_precision_error (pos : ix.blocks[i]? = some e.block) (wire : BlockAt limits w e)
    (cap : File.Budget limits.observation ix e.batch.rows)
    (localCap : LocalFits limits input e) (obs : File.Observed .physical ix e.batch y)
    (bad : e.batch.firstFailure j) :
    readAt .physical limits input i = .ok (some y) ∧
      readAt .checked limits input i = .error (.record i (.precision j)) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.indexed_precision_error w pos wire cap localCap obs bad

/-- A valid checked prefix and the first failing record suffice. The full index
remains witnessed, but there are no payload or codec assumptions on the suffix. -/
theorem first_precision_error {earlier : List Entry} {rest : List FileBlock}
    (order : ix.blocks = earlier.map Entry.block ++ e.block :: rest)
    (good : ∀ t ∈ earlier, BlockAt limits w t ∧ LocalFits limits input t ∧ t.batch.valid .checked)
    (wire : BlockAt limits w e) (localCap : LocalFits limits input e)
    (cap : File.Budget limits.observation ix (totalRows earlier + e.batch.rows))
    (obs : File.Observed .physical ix e.batch y) (bad : e.batch.firstFailure j) :
    read .checked limits input = .error (.record earlier.length (.precision j)) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.first_precision_error w order good wire localCap cap obs bad

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch
