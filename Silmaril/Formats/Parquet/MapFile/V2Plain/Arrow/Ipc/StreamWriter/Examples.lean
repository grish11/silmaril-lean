module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Thms
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Examples

/-! Synthetic cuts. Admission charges both empty batches and every
physical occurrence of a key. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.Examples

open BodyWriter.Examples (sample)

def caps : Caps := ⟨⟨⟨320, 64, 4, 3, 4⟩, 6, 6⟩, 1632⟩
def parts : Groups := [[], sample, [], sample]

theorem fits : Fits caps 3 "街" parts := by
  unfold Fits Totals SchemaWriter.Fits PerRecord RecordWriter.Fits BodyWriter.Fits
  decide +kernel

theorem read_emitted :
    emit caps 3 "街" parts = .ok (bytes "街" parts) ∧
    Wire caps (bytes "街" parts) "街" 320 1624 (batches "街" parts) ∧
    Ipc.read caps (bytes "街" parts) = .ok ⟨"街", parts, by decide +kernel⟩ :=
  ⟨(readback fits).1, wire fits, (typed fits (by decide +kernel)).1⟩

theorem middle :
    records caps (bytes "街" parts) "街" 2 976 3 3 2 = .ok (placed "街" 976 [[], sample]) :=
  resume (ps := [[], sample]) (qs := [[], sample]) fits

theorem empty_cuts :
    byteSize "m" [] = 336 ∧ byteSize "m" [[]] = 632 ∧ byteSize "m" [[], []] = 928 ∧
      (batches "街" parts).map (·.offset) = [328, 624, 976, 1272] := by decide +kernel

theorem short_totals :
    emit {caps with record.ipc.batches := 3} 3 "街" parts = .error .batchLimit ∧
    emit {caps with record.totalRows := 5} 3 "街" parts = .error .rowLimit ∧
    emit {caps with record.totalChildren := 5} 3 "街" parts = .error .entryLimit ∧
    emit {caps with maxBytes := 1631} 3 "街" parts = .error (.schema .byteLimit) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem short_schema :
    emit {caps with record.ipc.metadataBytes := 319} 3 "街" parts = .error (.schema .metadataLimit) ∧
    emit {caps with record.ipc.fields := 3} 3 "街" parts = .error (.schema .fieldLimit) :=
  ⟨rfl, rfl⟩

theorem short_record :
    emit caps 2 "街" parts = .error (.record 1 (.body .entryLimit)) := by
  refine record_error (ps := [[]]) (rs := sample) (post := [[], sample]) ?_ ?_ rfl
  · exact fits.1
  · unfold PerRecord RecordWriter.Fits BodyWriter.Fits; decide +kernel

theorem short_body :
    emit {caps with record.ipc.bodyBytes := 63} 3 "街" parts = .error (.record 1 (.body .byteLimit)) := by
  refine record_error (ps := [[]]) (rs := sample) (post := [[], sample]) ?_ ?_ rfl
  · exact fits.1
  · unfold PerRecord RecordWriter.Fits BodyWriter.Fits; decide +kernel

theorem short_rows :
    emit {caps with record.ipc.rows := 2} 3 "街" parts = .error (.record 1 (.body .rowLimit)) := by
  refine record_error (ps := [[]]) (rs := sample) (post := [[], sample]) ?_ ?_ rfl
  · exact fits.1
  · unfold PerRecord RecordWriter.Fits BodyWriter.Fits; decide +kernel

def repeated : Groups := [BodyWriter.Examples.duplicate, []]

theorem duplicate_fits : Fits caps 3 "m" repeated := by
  unfold Fits Totals SchemaWriter.Fits PerRecord RecordWriter.Fits BodyWriter.Fits
  decide +kernel

theorem duplicate_read :
    physical caps (bytes "m" repeated) = .ok ("m", batches "m" repeated) ∧
    Ipc.read caps (bytes "m" repeated) = .error .duplicate :=
  duplicate duplicate_fits (by decide +kernel)

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.Examples
