module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Thms
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Examples

/-! Synthetic record inputs. The prefix and suffix are opaque. The
overflow controls call only the numeric preflight. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.Examples

open Feather.V2.MapInt32 (readRecord)
open BodyWriter.Examples (sample)

def caps : Caps := ⟨⟨⟨280, 64, 4, 3, 0⟩, 7, 8⟩, 0⟩

theorem fits : Fits caps.record.ipc 3 sample.length (BodyWriter.entries sample).length := by
  unfold Fits BodyWriter.Fits
  decide +kernel

theorem exact_frame :
    emit caps.record.ipc 3 sample = .ok (frame sample) ∧
    Arrow.StreamWriter.emitFrame caps.record.ipc (message sample) (BodyWriter.body sample) = .ok (frame sample) :=
  ⟨emit_iff.mpr ⟨fits, rfl⟩, shared fits⟩

def source := KBytes.leaf 8 42 ++ (frame sample ++ KBytes.leaf 1 43)

theorem placed_record :
    Record caps source "m" 8 (batch "m" 8 sample) ∧
    readRecord caps.record (field "m") source 4 5 8 = .ok (batch "m" 8 sample) ∧
    next (batch "m" 8 sample) = 360 := by
  obtain ⟨wf, w, _⟩ := placement (.leaf 8 42) (.leaf 1 43) sample rfl rfl
  exact ⟨selected fits wf rfl w, (read_iff fits wf rfl w).mpr (by decide +kernel), rfl⟩

theorem counters (b : Feather.V2.MapInt32.Batch) :
    readRecord caps.record (field "m") source 5 5 8 ≠ .ok b ∧
    readRecord caps.record (field "m") source 4 6 8 ≠ .ok b := by
  obtain ⟨wf, w, _⟩ := placement (.leaf 8 42) (.leaf 1 43) sample rfl rfl
  exact ⟨short_counter fits wf rfl w (by decide +kernel) b, short_counter fits wf rfl w (by decide +kernel) b⟩

def zero : Caps := ⟨⟨⟨280, 8, 4, 0, 0⟩, 0, 0⟩, 0⟩

theorem zero_rows :
    emit zero.record.ipc 0 [] = .ok (frame []) ∧ (frame []).len = 296 ∧
    readRecord zero.record (field "m") (frame []) 0 0 0 = .ok (batch "m" 0 []) := by
  have ok : Fits zero.record.ipc 0 0 0 := by unfold Fits BodyWriter.Fits; decide +kernel
  exact ⟨emit_iff.mpr ⟨ok, rfl⟩, (frame_extent []).2.1,
    (read_iff (rs := []) (c := zero) ok (frame_extent []).1 rfl .self).mpr ⟨by decide, by decide⟩⟩

theorem short :
    emit {caps.record.ipc with metadataBytes := 279} 3 sample = .error .metadataLimit ∧
    emit {caps.record.ipc with fields := 3} 3 sample = .error .fieldLimit ∧
    emit {caps.record.ipc with rows := 2} 3 sample = .error (.body .rowLimit) ∧
    emit caps.record.ipc 2 sample = .error (.body .entryLimit) ∧
    emit {caps.record.ipc with bodyBytes := 63} 3 sample = .error (.body .byteLimit) ∧
    emit {zero.record.ipc with bodyBytes := 7} 0 [] = .error (.body .byteLimit) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def wide : Arrow.Limits := ⟨280, 2^64, 4, 2^63, 0⟩

theorem widths :
    check wide (2^31) 1 (2^31 - 1) = .ok () ∧
    check wide (2^31) 1 (2^31) = .error (.body .offsetWidth) ∧
    check wide 0 (2^63) 0 = .error (.body .rowWidth) ∧
    check wide 0 (2^61) 0 = .error (.body .bodyWidth) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.Examples
