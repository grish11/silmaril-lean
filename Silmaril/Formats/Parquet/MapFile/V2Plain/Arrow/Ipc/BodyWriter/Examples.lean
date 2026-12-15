module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Thms

/-! Synthetic physical bodies. The wide controls exercise the numeric
preflight alone and do not allocate large buffers. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.Examples

open Feather.V2.MapInt32 (Row RowsAt readRows)

def sample : List Row :=
  [none, some [], some [(-2147483648, none), (17, some 2147483647), (0, some (-2147483648))]]

def exactCap : Limits := ⟨3, 3, 64⟩

theorem sample_readback :
    emit exactCap sample = .ok (layout sample, body sample) ∧
    RowsAt (layout sample) (body sample) sample ∧ readRows (layout sample) (body sample) = .ok sample :=
  admitted (by unfold Fits; decide +kernel)

theorem windows :
    offsets sample = [0, 0, 0, 3] ∧
    (layout sample).buffers = [⟨0, 1⟩, ⟨8, 16⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 12⟩, ⟨40, 1⟩, ⟨48, 12⟩] ∧
    (body sample).readLE 0 1 = some 6 ∧ (body sample).readLE 40 1 = some 6 ∧
    (body sample).readLE 24 4 = some 0x80000000 ∧ (body sample).readLE 48 4 = some 0 ∧
    (body sample).readLE 52 4 = some 0x7fffffff ∧ (body sample).readLE 56 4 = some 0x80000000 := by
  have e : offsets sample = [0, 0, 0, 3] := by simp [offsets, sample, Arrow.RecursiveSchema.Batch.Writer.listOffsets]
  simp only [body, pieces, e, true_and]
  decide +kernel

theorem zero_rows :
    (body []).len = 8 ∧ offsets [] = [0] ∧ (layout []).buffers.length = 7 ∧
      RowsAt (layout []) (body []) [] :=
  ⟨by simpa [size, padded, bitmapSize, entries, Arrow.Writer.padding] using (extent (rs := [])).2.2,
    by simp [offsets, Arrow.RecursiveSchema.Batch.Writer.listOffsets], rfl,
    (admitted (l := ⟨0, 0, 8⟩) (rs := []) (by unfold Fits; decide +kernel)).2.1⟩

def noEntries : List Row := [none, some []]

theorem zero_entries :
    offsets noEntries = [0, 0, 0] ∧ readRows (layout noEntries) (body noEntries) = .ok noEntries :=
  ⟨by simp [offsets, noEntries, Arrow.RecursiveSchema.Batch.Writer.listOffsets],
    (admitted (l := ⟨2, 0, 24⟩) (rs := noEntries) (by unfold Fits; decide +kernel)).2.2⟩

def duplicate : List Row := [some [(1, none), (1, some 2)]]

theorem physical_duplicate : readRows (layout duplicate) (body duplicate) = .ok duplicate :=
  (admitted (l := exactCap) (rs := duplicate) (by unfold Fits; decide +kernel)).2.2

theorem short :
    emit {exactCap with rows := 2} sample = .error .rowLimit ∧
    emit {exactCap with entries := 2} sample = .error .entryLimit ∧
    emit {exactCap with bytes := 63} sample = .error .byteLimit ∧
    emit ⟨0, 0, 7⟩ [] = .error .byteLimit := ⟨rfl, rfl, rfl, rfl⟩

def wide : Limits := ⟨2^63, 2^31, 2^64⟩

theorem widths :
    check wide 1 (2^31 - 1) = .ok () ∧ check wide 1 (2^31) = .error .offsetWidth ∧
    check wide (2^63) 0 = .error .rowWidth ∧ check wide (2^61) 0 = .error .bodyWidth :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.Examples
