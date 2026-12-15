module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Thms

/-! Synthetic writer inputs and numeric boundaries. The width checks
exercise the preflight directly without allocating oversized strings. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.Examples

def limits : Caps := ⟨⟨⟨320, 0, 4, 0, 0⟩, 0, 0⟩, 336⟩

theorem unicode : Fits limits "街".utf8ByteSize 8 := by unfold Fits; decide +kernel

theorem unicode_readback :
    emptyStream limits "街" = .ok (frame "街" Arrow.StreamWriter.eos) ∧
      Ipc.read limits (frame "街" Arrow.StreamWriter.eos) = .ok ⟨"街", [], by decide⟩ :=
  ⟨(readback unicode).1, (readback unicode).2.1⟩

theorem short :
    check {limits with record.ipc.metadataBytes := 319} 3 8 = .error .metadataLimit ∧
    check {limits with record.ipc.fields := 3} 3 8 = .error .fieldLimit ∧
    check {limits with maxBytes := 335} 3 8 = .error .byteLimit ∧
    check limits 0 8 = .error .emptyName := ⟨rfl, rfl, rfl, rfl⟩

def wide : Caps := {limits with record.ipc.metadataBytes := 2^31, maxBytes := 2^31 + 16}

theorem boundary :
    check wide (2^31 - 325) 8 = .ok () ∧
    check wide (2^31 - 324) 8 = .error .width ∧
    check wide (2^32 + 3) 8 = .error .width :=
  ⟨check_iff.mpr (by unfold Fits; decide +kernel), too_wide (by omega), too_wide (by omega)⟩

/-- This suffix has no envelope. The header still advances to its first octet. -/
theorem opaque_tail :
    start limits (frame "m" (.leaf 1 42)) = .ok ("m", 328) :=
  (prepend_read (name := "m") (tail := .leaf 1 42) (by unfold Fits; decide +kernel) rfl).2

theorem bad_cache :
    prepend limits "m" (.node 1 .empty .empty) = .error .suffix := rfl

theorem missing_eos :
    Ipc.read limits (frame "m" (.leaf 1 42)) =
      .error (.record 0 328 (.envelope (.malformed .truncated))) :=
  Ipc.truncated (bs := []) ⟨header (by unfold Fits; decide +kernel) rfl, .nil _, by decide, by decide, by decide⟩
    (by decide) (by decide +kernel)

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.Examples
