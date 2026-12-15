module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Examples
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Checks

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2 Snapshot.FlatInt32Dictionary.V2.Examples
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks Separate spans disjoint_iff)
open DictionaryChunk.V2 (ColumnWire Block)

public theorem strict :
    ∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.LocalLayout ∧ f.LayoutRead ∧
      (readAll limits (ToIpc.schema f.fields) source).collect = .ok ⟨f.denote, .eos⟩ := by
  obtain ⟨f, src, data, fits⟩ := twoGroups.1
  have beginAt : f.footer.start = 86 := by
    have stop := f.framed.stop
    have size := f.framed.width
    rw [src, show source.length = 187 by decide +kernel] at stop
    rw [src, show Footer.footerLength source = 93 by decide +kernel] at size
    omega
  have layout : f.LocalLayout := by
    constructor
    · intro g hg i c hc
      have mem := List.mem_of_getElem? hc
      simp only [data, metadata, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> cases List.mem_singleton.mp mem <;>
        simp [Layout.Declared, Layout.Covers, chunk]
    · rw [data]
      simp [metadata, group, chunk, GroupTotals]
    · rw [beginAt, data]
      refine ⟨[⟨4, 45⟩, ⟨45, 86⟩], by decide +kernel, ?_⟩
      unfold Separate
      decide
  obtain ⟨actual, _, table⟩ := f.layout_eos layout fits
  exact ⟨f, src, data, layout, actual, src ▸ table⟩

public theorem group_limits :
    GroupTotals { group true with totalCompressedSize := some 41 } ∧
    ¬ GroupTotals { group true with totalCompressedSize := some 40 } ∧
    ¬ GroupTotals { group true with totalByteSize := 40 } ∧
    DisjointChunks 86 [group true, group false] ∧ ¬ DisjointChunks 86 [group false, group false] := by
  have rev : spans 86 [group true, group false] = some [⟨45, 86⟩, ⟨4, 45⟩] := by decide +kernel
  have duplicate : spans 86 [group false, group false] = some [⟨4, 45⟩, ⟨4, 45⟩] := by decide +kernel
  rw [disjoint_iff rev, disjoint_iff duplicate]
  unfold GroupTotals Separate
  decide +kernel

public theorem optional (tail : List UInt8) :
    let m := DictionaryChunk.V2.Examples.column
    ∃ d bs, ColumnWire DictionaryChunk.V2.Examples.limits (DictionaryChunk.V2.Examples.source tail)
      84 ⟨"x", .optional⟩ 8 m ⟨4, 84⟩ d bs ∧
      Layout.extent d bs = 80 ∧ Layout.Accounted m (d.frame :: bs.map Block.frame) ∧
      ¬ (∀ f ∈ d.frame :: bs.map Block.frame, Layout.Advertises [0, 8] f) ∧
      DictionaryChunk.scanColumn DictionaryChunk.V2.Examples.limits (DictionaryChunk.V2.Examples.source tail)
        84 ⟨"x", .optional⟩ 8 { m with encodings := [0, 8] } = .ok DictionaryChunk.V2.Examples.slots := by
  obtain ⟨⟨d, bs, w, _⟩, read⟩ := DictionaryChunk.V2.Examples.scan tail
  have stored := (Layout.sizes w).2.2
  change (80 : Int) = ↑(Layout.extent d bs) at stored
  refine ⟨d, bs, w, by omega, (Layout.declared_iff w).mp ?_, ?_, ?_⟩
  · unfold Layout.Declared Layout.Covers; decide
  · rw [← Layout.covers_iff w]
    unfold Layout.Covers; decide
  · exact (Layout.scanColumn_declarations [0, 8] _).trans read

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Checks
