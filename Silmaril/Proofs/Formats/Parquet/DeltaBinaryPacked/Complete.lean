module

public import Silmaril.Formats.Parquet.DeltaBinaryPacked.Defs
import Silmaril.Formats.Parquet.DeltaBinaryPacked.Thms
import Silmaril.Formats.Parquet.Hybrid.Thms
import Silmaril.Formats.Parquet.Hybrid.Unsigned.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaBinaryPacked.Complete

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.DeltaBinaryPacked
open Silmaril.Formats.Parquet.DeltaBinaryPacked.Internal

variable {p : Physical} {l : Limits} {n : Nat} {s : Bytes} {x : Stream}

private theorem unsigned {bits v : Nat} (pos : 0 < bits) (fits : v < 2 ^ bits) (tail : List UInt8) :
    readUnsigned bits (Hybrid.uleb v ++ tail) = .ok (v, tail) := by
  have bound : v < 128 ^ ((bits + 6) / 7) := by
    rw [show 128 = 2^7 by decide, ← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))
  simp [readUnsigned, Hybrid.readULEB_complete (by omega) bound tail, fits, Except.mapError, bind, Except.bind]

private theorem header {h : Header} (codes : h.CodesFit p) (tail : List UInt8) :
    readHeader p (h.wire ++ tail) = .ok (h, tail) := by
  obtain ⟨b, k, t, f⟩ := codes
  have pos : 0 < p.bits := by cases p <;> decide
  simp [readHeader, Header.wire, List.append_assoc, unsigned (by decide : 0 < 31) b,
    unsigned (by decide : 0 < 31) k, unsigned (by decide : 0 < 31) t, unsigned pos f, bind, Except.bind]
  rfl

private theorem validate {h : Header} (v : h.Valid l n) : validateHeader l n h = .ok () := by
  obtain ⟨total, pos, multiple, count, divides, size, aligned, block, minis⟩ := v
  simp [validateHeader, total, multiple, divides, aligned, Nat.ne_of_gt pos, Nat.ne_of_gt count,
    Nat.not_lt.mpr block, Nat.not_lt.mpr minis, Nat.not_lt.mpr size]

private theorem minis {size : Nat} {ms : List Miniblock} (fit : MiniblocksFit p size n ms)
    (unused tail : List UInt8) :
    readMiniblocks p size (ms.map Miniblock.width ++ unused) n (ms.flatMap Miniblock.payload ++ tail) =
      .ok (ms, unused, tail) := by
  induction fit with
  | done => simp [readMiniblocks]
  | @use k m rest positive width extent _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      have chunk : Hybrid.takeExact (size / 8 * m.width.toNat)
          (m.payload ++ (rest.flatMap Miniblock.payload ++ tail)) =
          .ok (m.payload, rest.flatMap Miniblock.payload ++ tail) :=
        Hybrid.takeExact_ok_iff.mpr ⟨extent, rfl⟩
      simp [List.append_assoc, readMiniblocks, Nat.not_lt.mpr width, chunk, ih, Except.mapError, bind, Except.bind]
      rfl

private theorem block {h : Header} {b : Block} (minimum : b.minimumCode < 2 ^ p.bits)
    (table : b.miniblocks.length + b.unusedWidths.length = h.miniblockCount)
    (fit : MiniblocksFit p h.miniblockSize b.count b.miniblocks) (tail : List UInt8) :
    readBlock p h b.count (b.wire ++ tail) = .ok (b, tail) := by
  let widths := b.miniblocks.map Miniblock.width ++ b.unusedWidths
  let data := b.miniblocks.flatMap Miniblock.payload ++ tail
  have widthRead : Hybrid.takeExact h.miniblockCount (widths ++ data) = .ok (widths, data) :=
    Hybrid.takeExact_ok_iff.mpr ⟨by simpa [widths] using table, rfl⟩
  have pos : 0 < p.bits := by cases p <;> decide
  have wire : b.wire ++ tail = Hybrid.uleb b.minimumCode ++ (widths ++ data) := by
    simp [Block.wire, widths, data, List.append_assoc]
  rw [wire]
  simp only [readBlock, unsigned pos minimum, widthRead, Except.mapError, bind, Except.bind]
  simp [widths, data, minis fit]
  rfl

private theorem blocks {h : Header} {bs : List Block} (fit : BlocksFit p h n bs)
    {fuel : Nat} (enough : bs.length ≤ fuel) (tail : List UInt8) (acc : List Block) :
    readBlocks p h fuel n (bs.flatMap Block.wire ++ tail) acc = .ok (acc.reverse ++ bs, tail) := by
  induction fit generalizing fuel acc with
  | done => simp [readBlocks]
  | @use remaining b rest positive count minimum table fit _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      cases remaining with
      | zero => omega
      | succ k =>
        have more : rest.length ≤ fuel := by simpa using enough
        simp [readBlocks, List.append_assoc, ← count, block minimum table fit, ih more, bind, Except.bind]

public theorem parsePrefix_complete {rest : List UInt8} (size : s.length ≤ l.bytes)
    (bytes : s.toList = x.wire ++ rest) (valid : x.Valid p l n) :
    parsePrefix p l n s = .ok (x, rest) := by
  simp [parsePrefix, Nat.not_lt.mpr size, Nat.not_lt.mpr valid.valueLimit, bytes, Stream.wire, List.append_assoc,
    header valid.codes, validate valid.geometry, blocks valid.layout valid.blockLimit, bind, Except.bind]
  rfl

end Silmaril.Proofs.Formats.Parquet.DeltaBinaryPacked.Complete
