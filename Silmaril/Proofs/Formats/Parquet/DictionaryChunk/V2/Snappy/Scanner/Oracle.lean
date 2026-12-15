module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Thms
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples
import all Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk.V2.Snappy DictionaryChunk.V2.Snappy.Scanner
open DictionaryChunk.V2.Snappy.Examples (source column limits stop)

public theorem scan (c : Bool) (tail : List UInt8) :
    Scanner.scanColumn limits ⟨stop c - 4, 89⟩ (source c tail) (stop c) ⟨"x", .optional⟩ 8 (column c) =
      .ok DictionaryChunk.V2.Fallback.Examples.slots := by
  obtain ⟨d, i, p, w, _, _, _, _, _, accounted, stored, expanded, _, decoded, _⟩ :=
    DictionaryChunk.V2.Snappy.Examples.chunk c tail
  apply (Scanner.scanColumn_ok_iff w).mpr
  exact ⟨w.declared_iff.mpr accounted, stored.le, expanded.le, Except.ok.inj (decoded.symm.trans w.slots.2.2.1)⟩

public theorem limits_refused (tail : List UInt8) :
    let run := fun cap => Scanner.scanColumn limits cap (source true tail) 97 ⟨"x", .optional⟩ 8 (column true)
    run ⟨92, 89⟩ = .error .storedLimit ∧ run ⟨93, 88⟩ = .error .expandedLimit := by
  constructor <;> rfl

public theorem wrong_offset (tail : List UInt8) :
    Scanner.scanColumn limits ⟨93, 89⟩ (source true tail) 97 ⟨"x", .optional⟩ 8
      { column true with dataPageOffset := 29 } = .error (.column .dataOffset) := by
  obtain ⟨_, i, _, w, _, _, _, _, read, _⟩ := DictionaryChunk.V2.Snappy.Examples.chunk true tail
  have loc : locate limits ⟨93, 89⟩ 97 ⟨"x", .optional⟩ 8 { column true with dataPageOffset := 29 } =
      .ok ⟨4, stop true⟩ := rfl
  have offset : (i.frame.header.start : Int) = 28 := Option.some.inj w.framed.2.2.2
  unfold Scanner.scanColumn
  rw [loc]
  simp [read, scanFrames, w.framed.2.2.1, offset, Except.mapError, bind, Except.bind]

public theorem wrong_total (tail : List UInt8) :
    Scanner.scanColumn limits ⟨93, 89⟩ (source true tail) 97 ⟨"x", .optional⟩ 8
      { column true with totalUncompressedSize := 88 } = .error .expandedSize := by
  obtain ⟨d, i, p, w, _, _, _, _, read, _, _, expanded, _⟩ := DictionaryChunk.V2.Snappy.Examples.chunk true tail
  have loc : locate limits ⟨93, 89⟩ 97 ⟨"x", .optional⟩ 8 { column true with totalUncompressedSize := 88 } =
      .ok ⟨4, stop true⟩ := rfl
  have offset : (i.frame.header.start : Int) = (column true).dataPageOffset := Option.some.inj w.framed.2.2.2
  have size : expandedSize [d.frame, i.frame, p.frame] = 89 := w.sizes.2.1.trans expanded
  unfold Scanner.scanColumn
  rw [loc]
  simp [read, scanFrames, w.framed.2.2.1, offset, size, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle
