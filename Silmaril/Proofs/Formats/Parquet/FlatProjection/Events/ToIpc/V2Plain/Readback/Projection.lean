module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection

open Silmaril.Formats
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events
open Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

variable {checked : Checked} {limits : Limits} {output : Arrow.ObservationLimits}
  {input : Silmaril.Formats.Bytes} {ordinals : Array Nat}

/-- The first position fixes the batch count and each row count. The
checked width rules out extra columns beyond the witnessed positions. -/
private theorem observation_eq {framing : Page.Limits} (p : Int32Projection checked framing)
    (nonempty : 0 < checked.width) (trace : Trace checked)
    (each : ∀ i : Fin checked.width,
      (observation trace).batches.map (fun b => (b.rowCount, b.columns[i.val]?)) =
        List.ofFn (fun j => (checked.snapshot.metadata.rowGroups[j.val].numRows.toNat, some (.int32 (p.slots i j))))) :
    observation trace = p.ipcStream := by
  let first : Fin checked.width := ⟨0, nonempty⟩
  have count := congrArg List.length (each first)
  simp only [observation, List.length_map, List.length_ofFn] at count
  refine congrArg₂ Arrow.MixedFlat.Timestamp.Stream.mk (congrArg fields p.schema_eq) ?_
  apply List.ext_getElem (by simp [count])
  intro j hj hk
  simp only [List.getElem_map, List.getElem_ofFn]
  have lt : j < checked.snapshot.metadata.rowGroups.length := by simpa using hk
  let b := trace.batches[j]'(count.symm ▸ lt)
  have slot (i : Fin checked.width) :
      ((batchInput b).rowCount, (batchInput b).columns[i.val]?) =
        (checked.snapshot.metadata.rowGroups[j].numRows.toNat, some (.int32 (p.slots i ⟨j, lt⟩))) := by
    have h := congrArg (fun xs => xs[j]?) (each i)
    simpa only [observation, List.getElem?_map, List.getElem?_eq_getElem (count.symm ▸ lt),
      Option.map_some, List.getElem?_ofFn, dite_eq_left lt, Option.some.injEq] using h
  refine congrArg₂ Arrow.MixedFlat.Timestamp.Batch.mk (congrArg Prod.fst (slot first)) ?_
  change (batchInput b).columns = _
  apply List.ext_getElem (by rw [(batchInput_exact b).2.1, List.length_ofFn])
  intro i hi hi'
  have h := congrArg Prod.snd (slot ⟨i, by simpa using hi'⟩)
  simpa only [List.getElem_ofFn, List.getElem?_eq_getElem hi, Option.some.injEq] using h

theorem convert_int32_eos (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (eos : (checked.trace limits).termination = .eos) :
    convert limits output input ordinals =
      (Arrow.MixedFlat.Timestamp.Writer.emit output p.ipcStream).mapError .writer := by
  obtain ⟨_, width, _⟩ := openFile_exact opened
  have read := readAll_opened opened
  have obs := observation_eq p (width.symm ▸ nonempty) (checked.trace limits)
    (fun i => (readAll_int32 opened (p.selected i) (p.witness i) read eos).2.2.2)
  rw [convert_eos read eos, obs]

theorem convert_readback_int32_projection {wire : KBytes} (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (written : convert limits output input ordinals = .ok wire) :
    (checked.trace limits).termination = .eos ∧
      Arrow.MixedFlat.Timestamp.read output wire = .ok p.ipcStream ∧
      ∃ start, Arrow.MixedFlat.Timestamp.readSchema output.ipc wire = .ok (p.ipcStream.fields, start) ∧
        Arrow.MixedFlat.Timestamp.BatchesWire output wire p.ipcStream.fields output.ipc.batches 0 start
          p.ipcStream.batches := by
  obtain ⟨_, width, _⟩ := openFile_exact opened
  obtain ⟨_, _, start, read, eos, native, header, records⟩ := convert_readback written
  cases Except.ok.inj ((readAll_opened opened).symm.trans read)
  have obs : observation (checked.trace limits) = p.ipcStream := by
    apply observation_eq p (width.symm ▸ nonempty)
    intro i
    obtain ⟨_, _, _, _, decoded, _, _, _, _, slots⟩ :=
      convert_readback_int32 opened (p.selected i) (p.witness i) written
    rw [Except.ok.inj (native.symm.trans decoded)]
    exact slots
  rw [← obs]
  exact ⟨eos, native, start, header, records⟩

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection
