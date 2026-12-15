module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Page.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile
open Ordered.Codec.V2Plain Ordered.Codec.V2Plain.Layout
open RecursiveSchema.Repeated.Chunk (rawChunkBytes storedChunkBytes)

public theorem separate_iff {a b : Footer.Span} (ha : a.start < a.stop) (hb : b.start < b.stop) :
    Separate a b ↔ ¬ ∃ i, a.start ≤ i ∧ i < a.stop ∧ b.start ≤ i ∧ i < b.stop := by
  unfold Separate
  constructor
  · rintro h ⟨i, _⟩; omega
  · intro h
    by_contra overlap
    apply h
    exact ⟨max a.start b.start, by omega⟩

variable {limits : Page.Limits} {source : Bytes} {footerStart : Nat}
  {cs : List Footer.ColumnChunk} {ps : List Chunk}

private theorem sums (w : List.Forall₂ (Framed limits source footerStart) cs ps)
    (exact : ∀ c ∈ cs, Sizes.ExactExpanded limits source footerStart c.metadata) :
    (cs.map (·.metadata.totalUncompressedSize)).sum = ((ps.map (fun p => rawChunkBytes p.frames)).sum : Nat) ∧
    (cs.map (·.metadata.totalCompressedSize)).sum = ((ps.map (fun p => storedChunkBytes p.frames)).sum : Nat) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons first _ ih =>
    rw [List.forall_mem_cons] at exact
    obtain ⟨raw, stored⟩ := ih exact.2
    obtain ⟨pos, frames⟩ := first
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, raw, stored,
      (Sizes.expanded_iff pos frames).mp exact.1, Sizes.stored_total pos frames, and_self]

public theorem groupTotals_iff {g : Footer.RowGroup}
    (w : List.Forall₂ (Framed limits source footerStart) g.columns ps)
    (exact : ∀ c ∈ g.columns, Sizes.ExactExpanded limits source footerStart c.metadata) :
    GroupTotals g ↔ FrameTotals g ps := by
  obtain ⟨raw, stored⟩ := sums w exact
  rw [GroupTotals, raw, stored, FrameTotals]

private theorem chunks (exact : ∀ c ∈ cs, Sizes.ExactExpanded limits source footerStart c.metadata) :
    ∃ ps, List.Forall₂ (Framed limits source footerStart) cs ps ∧
      cs.mapM (fun c => Page.columnSpan footerStart c.metadata) = some (ps.map Chunk.span) ∧
      ∀ p ∈ ps, Page.readChunk limits source p.span = .ok p.frames := by
  induction cs with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons c cs ih =>
    rw [List.forall_mem_cons] at exact
    obtain ⟨span, fs, pos, wire, _⟩ := exact.1
    obtain ⟨tail, aligned, spans, reads⟩ := ih exact.2
    refine ⟨⟨span, fs⟩ :: tail, .cons ⟨pos, wire⟩ aligned, ?_, ?_⟩
    · simp [pos, spans]
    · exact List.forall_mem_cons.mpr ⟨Page.HeaderWire.readChunk_wire wire, reads⟩

public theorem layout_read {l : Int32ByteArrayGroup.Limits} (file : File l) (layout : file.LocalLayout) :
    file.LayoutRead := by
  let reads (p : Chunk) := Page.readChunk l.column.framing file.bytes p.span = .ok p.frames
  let framed := Framed l.column.framing file.bytes file.footer.start
  have walk (gs : List Footer.RowGroup) (sub : gs ⊆ file.metadata.rowGroups) :
      ∃ parts : List (List Chunk),
        List.Forall₂ (fun g ps => FrameTotals g ps ∧
          List.Forall₂ (fun c p => framed c p ∧ reads p) g.columns ps) gs parts ∧
        spans file.footer.start gs = some (parts.flatten.map Chunk.span) ∧
        ∀ p ∈ parts.flatten, reads p := by
    induction gs with
    | nil => exact ⟨[], .nil, rfl, by simp⟩
    | cons g gs ih =>
      have mem := sub List.mem_cons_self
      have exact := layout.chunks g mem
      obtain ⟨ps, wire, pos, here⟩ := chunks exact
      obtain ⟨rest, tail, loc, more⟩ := ih (fun _ h => sub (.tail _ h))
      have totals := (groupTotals_iff wire exact).mp (layout.groups g mem)
      refine ⟨ps :: rest, .cons ⟨totals, wire.imp fun _ _ h => ⟨h, Page.HeaderWire.readChunk_wire h.2⟩⟩ tail, ?_, ?_⟩
      · unfold spans at loc ⊢
        simp [List.mapM_append, pos, loc]
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact here p h
        · exact more p h
  obtain ⟨parts, totals, pos, all⟩ := walk file.metadata.rowGroups (by simp)
  obtain ⟨ss, loc, disjoint⟩ := layout.separate
  rw [Option.some.inj (loc.symm.trans pos), List.pairwise_map] at disjoint
  refine ⟨parts, totals, disjoint.imp_of_mem ?_⟩
  intro a b ha hb sep
  refine ⟨sep, fun f hf h hh => ?_⟩
  have left := Page.readChunk_payloads_bounded (all a ha) f hf
  have right := Page.readChunk_payloads_bounded (all b hb) h hh
  rcases sep with ab | ba
  · exact .inl (left.chunkStop.trans (ab.trans right.chunkStart))
  · exact .inr (right.chunkStop.trans (ba.trans left.chunkStart))

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout
