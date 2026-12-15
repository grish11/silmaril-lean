module

public import Silmaril.Formats.Feather.V2.Dictionary.Updates.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates.Metadata
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates.Preflight

/-! The [IPC file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1540-L1569)
forbid replacement and apply deltas in footer order. Physical order may
differ. These laws isolate metadata preflight for an already supplied
field. Global file checks, the delta-count cap in the footer parser and
decoding dictionary bodies and record indices are separate obligations. -/

public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Updates

open Arrow (FileBlock)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File.Delta (OpenError Update)
open Arrow.Dictionary.File.Delta.Internal (Budget checkUpdate checkDeltas)

variable {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {f : Field} {delta : Bool}
  {i size : Nat} {d : FileBlock} {ds : List FileBlock} {b : Budget} {m : BatchMessage}
  {r : Except OpenError (List Entry × Budget)}

/-- Original table words suffice for the existing uncompressed message parser. -/
theorem metadata {ipc : Arrow.Limits} {s : KBytes} (w : HeaderAt ipc s m) :
    Arrow.Dictionary.readBatchMessage ipc s = .ok m :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.metadata w

/-- All three original Block words at the selected footer ordinal. -/
theorem footer_entry {ipc : Arrow.Limits} (v : FooterVector ipc input ds) (j : Fin ds.length) :
    Temporal.Metadata.BlockAt (input.slice v.span.start v.span.length) (v.first + 24 * j.val) ds[j.val] :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.footer_entry v j

/-- The trailer, root, vector and Block words determine the complete order. -/
theorem footer_unique {ipc : Arrow.Limits} {es : List FileBlock}
    (v : FooterVector ipc input ds) (u : FooterVector ipc input es) : ds = es :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.footer_unique v u

/-- Exact descriptor, message and next budget or the original native error. -/
theorem update_eq (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m) :
    (checkUpdate lim input f delta i d b).map (fun (u, next) => (entry u.val, next)) =
      (step lim.ipc f delta i d size m b).map (fun next => ((d, m), next)) :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.update_eq wf w

/-- The first failing check in step is the native refusal at this ordinal and offset. -/
theorem refused {e : OpenError} (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m)
    (bad : step lim.ipc f delta i d size m b = .error e) :
    checkUpdate lim input f delta i d b = .error e :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.refused wf w bad

/-- Recover the native checked update without taking it as a premise. -/
theorem accepted {next : Budget} (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m)
    (ok : step lim.ipc f delta i d size m b = .ok next) :
    ∃ u, checkUpdate lim input f delta i d b = .ok (u, next) ∧ entry u.val = (d, m) :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.accepted wf w ok

/-- Replay the delta suffix from any starting ordinal and remaining budget. -/
theorem deltas_eq (wf : input.wf = true) (w : Replay lim.ipc input f true i b ds r) :
    (checkDeltas lim input f i b ds).map (fun us => us.val.map entry) = r.map Prod.fst :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.deltas_eq wf w

/-- The two dictionary checks used by readIndexed, in original footer order.
On refusal the replay stops at that header, without requiring suffix metadata. -/
theorem preflight_eq {limits : Arrow.Dictionary.File.Delta.Limits}
    (v : FooterVector limits.file.ipc input (d :: ds))
    (w : Replay limits.file.ipc input f false 0 (initial limits) (d :: ds) r) :
    ((checkUpdate limits.file input f false 0 d (initial limits)).bind fun (base, next) =>
      (checkDeltas limits.file input f 1 next ds).map fun us => entry base.val :: us.val.map entry) =
      r.map Prod.fst :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.preflight_eq v w

/-- The descriptor and complete message determine the proof-carrying update. -/
theorem entry_injective (u v : Update lim input f delta) (e : entry u = entry v) : u = v :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.entry_injective u v e

/-- Exact successful extent, role, signed ID, limits and debit. -/
theorem step_iff {ipc : Arrow.Limits} {next : Budget} :
    step ipc f delta i d size m b = .ok next ↔
      8 + size = d.metadataLength ∧ m.bodyLength = d.bodyLength ∧
      m.kind = .dictionary f.id delta ∧ m.bodyLength ≤ ipc.bodyBytes ∧
      m.bodyLength ≤ b.bytes ∧ m.metadata.rowCount ≤ b.entries ∧
      b.size + m.metadata.rowCount ≤ b.work ∧
      next = ⟨b.bytes - m.bodyLength, b.entries - m.metadata.rowCount,
        b.work - (b.size + m.metadata.rowCount), b.size + m.metadata.rowCount⟩ :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.step_iff

/-- Conservation of all three budgets, including the sum of successive
dictionary sizes. The output retains the exact descriptor sequence. -/
theorem charges {ipc : Arrow.Limits} {xs : List Entry} {rest : Budget}
    (w : Replay ipc input f delta i b ds (.ok (xs, rest))) :
    xs.map Prod.fst = ds ∧
    rest.bytes + (xs.map fun e => e.2.bodyLength).sum = b.bytes ∧
    rest.entries + (xs.map fun e => e.2.metadata.rowCount).sum = b.entries ∧
    rest.work + work b.size xs = b.work ∧
    rest.size = b.size + (xs.map fun e => e.2.metadata.rowCount).sum :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.charges w

/-- Independent headers suffice for an outcome. The base case needs a
nonempty vector. For refusal a shorter witness suffices via Replay.refused. -/
theorem replay_exists {ipc : Arrow.Limits} (role : delta = true ∨ ds ≠ [])
    (frames : ∀ d ∈ ds, ∃ size m, FrameAt ipc input d.offset size m) :
    ∃ result, Replay ipc input f delta i b ds result :=
  Proofs.Formats.Feather.V2.Dictionary.Updates.replay_exists role frames

end Silmaril.Formats.Feather.V2.Dictionary.Updates
