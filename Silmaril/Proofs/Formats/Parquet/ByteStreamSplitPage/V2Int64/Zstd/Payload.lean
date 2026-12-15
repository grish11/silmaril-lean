module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Defs
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms
import Silmaril.Formats.Compression.Zstd.Format.Thms
import Silmaril.Formats.Parquet.FlatColumn.Zstd.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.Payload.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd

open Silmaril.Formats Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Parquet
open FlatColumn.Zstd (CompressionLimits decodePayload frameLimits)
open ByteStreamSplitPage.V2Int64.Zstd (Suffix)

public theorem header_complete {bytes : List UInt8} {h : Header}
    (wire : Format.HeaderWire bytes h) (rest : List UInt8) :
    parseHeader (bytes ++ rest) = some (h, rest) := by
  obtain ⟨d, window, did, fcs, rfl, reserved, win, dn, fn, rfl⟩ := wire
  have ok : ¬d.toNat / 8 % 2 = 1 := by omega
  by_cases single : d.toNat / 32 % 2 = 1
  · simp [single] at win fn
    subst window
    simp [parseHeader, ok, single, List.append_assoc, ← dn, ← fn]
  · simp [single] at win fn
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp win
    simp [parseHeader, ok, single, List.append_assoc, ← dn, ← fn]

public theorem frame_complete {l : CheckedFrame.Huffman.Limits} {input raw : List UInt8} {h : Header}
    (tree : l.tree = Format.rfcTree)
    (admit : Format.Admitted ⟨l.frame.output, l.commandsPerBlock⟩ input raw h)
    (size : input.length ≤ l.frame.input) (window : h.windowSize ≤ l.frame.window) :
    CheckedFrame.Huffman.decode l input = .ok raw := by
  apply CheckedFrame.Huffman.decode_complete _ size window
  obtain ⟨frame, commands, profile⟩ := l
  change profile = Format.rfcTree at tree
  subst profile
  obtain ⟨desc, blocks, chunks, trailer, final, split, header, more⟩ := admit
  exact ⟨desc ++ blocks, blocks, chunks, trailer, final, by simp [split], header_complete header blocks, more⟩

public theorem payload_iff {z : CompressionLimits} {b : Payload.Bounds} {flag : Bool}
    {stored raw : List UInt8} :
    decodePayload z b (if flag then 6 else 0) stored = .ok raw ↔
      Suffix z flag stored raw ∧ stored.length = b.compressedSize ∧ raw.length = b.expectedSize ∧
      b.compressedSize ≤ b.compressedLimit ∧ b.expectedSize ≤ b.outputLimit := by
  constructor
  · intro ok
    obtain ⟨sz, cap, out, room, cases⟩ := FlatColumn.Zstd.decodePayload_sound ok
    refine ⟨?_, sz, out, sz ▸ cap, out ▸ room⟩
    cases flag
    · rcases cases with ⟨_, eq⟩ | ⟨bad, _⟩
      · exact eq
      · contradiction
    · rcases cases with ⟨bad, _⟩ | ⟨_, h, wire, win⟩
      · contradiction
      · refine ⟨h, ?_, win⟩
        rw [out]
        exact Format.frameWire_admitted rfl wire
  · rintro ⟨wire, sz, out, cap, room⟩
    cases flag
    · have rawRead : Payload.decode b 0 stored = .ok raw :=
        (PageBody.decode_specified_iff (codec := .uncompressed) trivial).mpr ⟨wire, sz, cap, out, room⟩
      simp [decodePayload, rawRead, Except.mapError]
    · obtain ⟨h, admit, win⟩ := wire
      rw [out] at admit
      have read := frame_complete (l := frameLimits z b) rfl admit (Nat.le_of_eq sz) win
      simp [decodePayload, Nat.not_lt.mpr cap, Nat.not_lt.mpr room, Payload.hasLength_iff.mpr sz,
        read, out, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd
