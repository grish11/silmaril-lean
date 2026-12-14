module

public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Parquet.FlatScan.Snappy.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.FlatScan.Snappy.Thms
import Silmaril.Formats.Parquet.Payload.Thms
import Silmaril.Formats.Compression.Snappy.Wire.Thms
import Silmaril.Proofs.Formats.Parquet.PageBody.Bridge

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem decode_snappy_iff {bounds : Payload.Bounds} {input out : List UInt8} :
    Payload.decode bounds 1 input = .ok out ↔
      Silmaril.Formats.Compression.Snappy.Wire.Decodes input out ∧ input.length = bounds.compressedSize ∧
        bounds.compressedSize ≤ bounds.compressedLimit ∧ out.length = bounds.expectedSize ∧
        bounds.expectedSize ≤ bounds.outputLimit := by
  refine ⟨decode_specified_sound (codec := .snappy) trivial, ?_⟩
  rintro ⟨wire, size, stored, len, expanded⟩
  have decoded := Silmaril.Formats.Compression.Snappy.Wire.decode_iff.mpr ⟨wire, Nat.le_of_eq len⟩
  simp [Payload.decode, Nat.not_lt.mpr stored, Nat.not_lt.mpr expanded, Payload.hasLength_iff.mpr size,
    Payload.Codec.ofId, Payload.Internal.decodeCodec, decoded, len, bind, Except.bind]

theorem snappy_specified :
    ∀ codec, Payload.Codec.ofId Payload.Codec.snappy.id = some codec → Specified codec := by
  intro codec found
  cases Option.some.inj found
  trivial

/-- The existing Snappy INT32 PLAIN page callback supplies the page-body
relation under codec 1 for its exact framed body, within its limits. -/
theorem snappyInt32_decodePage_holds {limits : ScalarPage.Limits} {field : FlatScan.Field}
    {source : Silmaril.Formats.Bytes} {frame : Page.Frame} {slots : List (Option Int32)}
    (decoded : FlatScan.Snappy.decodePage limits field frame.value
      (FlatColumn.frameBody source frame) = .ok slots) :
    ∃ sizes version expanded,
      Holds Payload.Codec.snappy.id sizes version (FlatColumn.frameBody source frame).toList expanded ∧
      Fits limits sizes := by
  obtain ⟨base, layout, page, values, _, valid, wire, _⟩ := FlatScan.Snappy.decodeFrame_wire decoded
  obtain ⟨expanded, holds⟩ := holds_of_prepared wire snappy_specified
  exact ⟨_, _, expanded, holds, validateFor_fits valid⟩

end Silmaril.Proofs.Formats.Parquet.PageBody
