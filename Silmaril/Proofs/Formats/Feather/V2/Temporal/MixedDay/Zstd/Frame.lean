module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd

open Silmaril.Formats.Compression.Zstd

public theorem header {bytes : List UInt8} {h : Header}
    (w : Format.HeaderWire bytes h) (rest : List UInt8) :
    parseHeader (bytes ++ rest) = some (h, rest) := by
  obtain ⟨d, window, did, fcs, rfl, reserved, wd, didLen, size, rfl⟩ := w
  by_cases single : d.toNat / 32 % 2 = 1
  · simp only [single, ↓reduceIte] at wd
    subst window
    simp [single] at size
    simp [parseHeader, reserved, single, ← didLen, ← size, List.append_assoc]
  · simp only [single, ↓reduceIte] at wd
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp wd
    simp [single] at size
    simp [parseHeader, reserved, single, ← didLen, ← size, List.append_assoc]

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd

variable {limits : BodyCompression.Limits} {body : KBytes}

private theorem buffer {b : BodyCompression.ExpandedBuffer} (w : BufferAt limits body b) :
    BodyCompression.BufferWire limits body b := by
  obtain ⟨encoding, wf, len, meaning⟩ := w
  refine ⟨encoding, wf, len, ?_⟩
  cases eq : b.plan.encoding with
  | empty | literal => simpa only [eq] using meaning
  | zstd n =>
    rw [eq] at meaning
    obtain ⟨h, ⟨bytes, blocks, chunks, trailer, final, input, grammar, dict, chain, valid, flat,
      size, check⟩, window⟩ := meaning
    exact ⟨h, ⟨bytes ++ blocks, blocks, chunks, trailer, final, input.trans (List.append_assoc ..),
      header grammar blocks, dict, chain, valid, flat, size, check⟩, window⟩

public theorem buffers {ds : List Buffer} {bs : List BodyCompression.ExpandedBuffer}
    (w : BodyAt limits body ds bs) : BodyCompression.BuffersWire limits body ds bs :=
  ⟨w.source, w.layout, w.descriptors, fun b h => buffer (w.exact b h), w.expanded⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd
