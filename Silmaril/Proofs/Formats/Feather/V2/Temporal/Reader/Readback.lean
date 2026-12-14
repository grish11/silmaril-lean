module

public import Silmaril.Formats.Feather.V2.Temporal.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Defs
import Silmaril.Formats.Feather.V2.Temporal.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Reader

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Reader

private theorem blocks {limits : ObservationLimits} {input : KBytes}
    {fields : List MixedFlat.Timestamp.Field} {start prior cursor : Nat}
    {index : List FileBlock} {batches : List MixedFlat.Timestamp.Batch}
    (h : Reads limits input fields start prior cursor index batches)
    (layout : FileReader.BlocksFit start cursor index)
    (ws : List.Forall₂ (fun b t => Nonempty (RecordWire limits.ipc input fields b t)) index batches)
    (i : Nat) : readBlocks limits input fields i prior index = .ok batches := by
  induction h generalizing i with
  | eos => rfl
  | @record rows offset block rest batch tail address env read _ ih =>
    cases ws with | cons w more =>
      obtain ⟨w⟩ := w
      obtain ⟨_, _, size, _, _, _, next⟩ := layout
      subst offset
      have head : readBlock limits input fields rows block = .ok batch := by
        have length : 8 + (block.metadataLength - 8) = block.metadataLength := by omega
        simp [readBlock, env, length, w.message, read, Except.mapError, bind, Except.bind,
          pure, Except.pure]
      rw [readBlocks, head]
      simp [Except.mapError, bind, Except.bind, ih next more, pure, Except.pure]

theorem of_wire {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (w : WholeWire limits input t) : Reader.read limits input = .ok t := by
  obtain ⟨span, env, fields, _, trace⟩ := Silmaril.Formats.Feather.V2.Temporal.read_file w
  have eos := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.eos
  have width : w.footer.schema.fields.length ≤ limits.ipc.fields := w.fields.length_eq.le.trans w.fieldLimit
  have all := blocks trace w.blocks w.records 0
  simp [Reader.read, span, w.footerMetadata, env, Nat.not_lt.mpr w.batchLimit,
    w.blocks, eos, w.schemaMetadata, w.little, Nat.not_lt.mpr width, fields, all,
    Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Reader
