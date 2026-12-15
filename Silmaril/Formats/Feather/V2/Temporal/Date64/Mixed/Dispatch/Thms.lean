module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Read

/-! Conditional exactness for original IPC V5 blocks. Local source
and logical extent checks are separate from date validity and the
observation budgets. No arbitrary parser-to-witness converse. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch

open Arrow

variable {limits : Limits} {input : KBytes} {ix : File.Index}
  {e : Entry} {b : FileBlock} {i : Nat} {es : List Entry}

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
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.codec w mem r

/-- Reusing the index binding preserves the delimited codec path, even on failure. -/
theorem compressed_eq (mem : b ∈ ix.blocks) (cap : b.bodyLength ≤ limits.observation.ipc.bodyBytes)
    (prior : Nat) (c : Compressed.Codec) :
    readCompressed limits input ix prior b c =
      Compressed.readWith limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior c :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.compressed_eq w mem cap prior c

/-- Read one indexed extent, charging earlier rows without revisiting earlier payloads. -/
theorem block_iff (mem : e.block ∈ ix.blocks) (r : BlockAt limits w e) (prior : Nat) (y : Mixed.Result) :
    readBlock limits input ix prior e.block = .ok y ↔
      File.Budget limits.observation ix (prior + e.batch.rows) ∧
      LocalFits limits input e ∧ File.Observed ix e.batch y :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.block_iff w mem r prior y

include w in
/-- A missing ordinal has no payload checks. An empty record is still present. -/
theorem absent_iff :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.absent_iff w

/-- Only the selected block needs a witness. Its row and cell budgets start at zero. -/
theorem indexed_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) (y : Mixed.Result) :
    readAt limits input i = .ok (some y) ↔ File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ File.Observed ix e.batch y :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.indexed_iff w pos r y

/-- Only compressed paths require compactness. Check whole days at present selected slots. -/
theorem indexed_accepted_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ Mixed.Aligned e.batch.values :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.indexed_accepted_iff w pos r

/-- Retain the exact schema, field positions, ordered slots and physical batch cuts. -/
theorem whole_iff (f : FileAt limits input ix es) (out : File.Table) :
    read limits input = .ok out ↔ File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ out.schema = ix.schema ∧
      List.Forall₂ (File.Observed ix) (es.map Entry.batch) out.batches :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.whole_iff f out

/-- Every record pays its local bounds. Rows and cells accumulate across codecs. -/
theorem whole_accepted_iff (f : FileAt limits input ix es) :
    (∃ out, read limits input = .ok out) ↔ File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ ∀ e ∈ es, Mixed.Aligned e.batch.values :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.whole_accepted_iff f

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch
