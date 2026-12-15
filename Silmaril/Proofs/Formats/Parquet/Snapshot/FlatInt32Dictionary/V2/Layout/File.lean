module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Column
import Silmaril.Formats.Parquet.DictionaryChunk.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Page.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary.V2 Snapshot.FlatInt32Dictionary.V2.Layout
open WholeFile.Ordered.Codec.V2Plain.Layout (Chunk GroupTotals FrameTotals spans)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)

-- Summation only needs the two size equalities, irrespective of page kinds.
public theorem groupTotals_iff {g : Footer.RowGroup} {ps : List Chunk}
    (all : List.Forall₂ (fun c p => Accounted c.metadata p.frames) g.columns ps) :
    GroupTotals g ↔ FrameTotals g ps := by
  have sum {cs : List Footer.ColumnChunk} {xs : List Chunk}
      (pairs : List.Forall₂ (fun c p => Accounted c.metadata p.frames) cs xs)
      (decl : Footer.ColumnMetadata → Int) (size : List Page.Frame → Nat)
      (eq : ∀ m fs, Accounted m fs → decl m = (size fs : Int)) :
      (cs.map fun c => decl c.metadata).sum = ((xs.map fun p => size p.frames).sum : Nat) := by
    induction pairs with
    | nil => rfl
    | cons here _ ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, eq _ _ here, ih]
  rw [GroupTotals, FrameTotals,
    sum all Footer.ColumnMetadata.totalCompressedSize storedChunkBytes (fun _ _ h => h.2.1),
    sum all Footer.ColumnMetadata.totalUncompressedSize rawChunkBytes (fun _ _ h => h.2.2)]

variable {l : Snapshot.FlatInt32Dictionary.Limits} (file : File l)

private abbrev Reads (p : Chunk) : Prop :=
  Page.readChunk l.dictionary.page file.bytes p.span = .ok p.frames

private abbrev Matches (c : Footer.ColumnChunk) (p : Chunk) : Prop :=
  Page.columnSpan file.footer.start c.metadata = some p.span ∧ Reads file p ∧ Accounted c.metadata p.frames

private abbrev Groups (gs : List Footer.RowGroup) (ps : List (List Chunk)) : Prop :=
  List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (Matches file) g.columns xs) gs ps

private theorem columnAt {g : Footer.RowGroup} (hg : g ∈ file.metadata.rowGroups)
    (i : Fin file.fields.length) {c : Footer.ColumnChunk} (hc : g.columns[i.val]? = some c) :
    ∃ p : Chunk, Page.columnSpan file.footer.start c.metadata = some p.span ∧ Reads file p ∧
      (Declared file.fields[i.val].layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨_, span, d, bs, loc, wire, _⟩ := file.ordered.get hj (file.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans hc)
  exact ⟨⟨span, d.frame :: bs.map DictionaryChunk.V2.Block.frame⟩,
    (DictionaryChunk.read_admitted (DictionaryChunk.V2.read_wire wire)).interval,
    Page.HeaderWire.readChunk_dictionary wire.frames, declared_iff wire⟩

private theorem assemble {α β : Type} {rel : α → β → Prop} {xs : List α}
    (all : ∀ x ∈ xs, ∃ y, rel x y) : ∃ ys, List.Forall₂ rel xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, pair⟩ := all x (.head _)
    obtain ⟨ys, rest⟩ := ih (fun z mem => all z (.tail _ mem))
    exact ⟨y :: ys, .cons pair rest⟩

private theorem groups (h : file.LocalLayout) :
    ∃ parts, Groups file file.metadata.rowGroups parts := by
  apply assemble
  intro g hg
  have arity : g.columns.length = file.fields.length := by
    simpa [file.shape, schemaElements] using congrArg List.length (file.valid.groups g hg).2.2.1
  have cols : ∃ ps, List.Forall₂ (Matches file) g.columns ps := by
    apply assemble
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    let i : Fin file.fields.length := ⟨j, arity ▸ hj⟩
    have at_ := List.getElem?_eq_getElem hj
    obtain ⟨p, pos, read, eq⟩ := columnAt file hg i at_
    exact ⟨p, pos, read, eq.mp (h.columns g hg i _ at_)⟩
  obtain ⟨ps, pairs⟩ := cols
  exact ⟨ps, (groupTotals_iff (pairs.imp fun _ _ p => p.2.2)).mp (h.groups g hg), pairs⟩

private theorem locations {gs : List Footer.RowGroup} {ps : List (List Chunk)} (all : Groups file gs ps) :
    spans file.footer.start gs = some (ps.flatten.map Chunk.span) ∧ ∀ p ∈ ps.flatten, Reads file p := by
  have cols {cs : List Footer.ColumnChunk} {xs : List Chunk} (pairs : List.Forall₂ (Matches file) cs xs) :
      cs.mapM (fun c => Page.columnSpan file.footer.start c.metadata) = some (xs.map Chunk.span) ∧
        ∀ p ∈ xs, Reads file p := by
    induction pairs with
    | nil => simp
    | cons first _ ih =>
      exact ⟨by simp [first.1, ih.1], List.forall_mem_cons.mpr ⟨first.2.1, ih.2⟩⟩
  unfold spans
  induction all with
  | nil => simp
  | cons first _ ih =>
    obtain ⟨pos, read⟩ := cols first.2
    refine ⟨by simp [List.mapM_append, pos, ih.1], ?_⟩
    intro p hp
    exact (List.mem_append.mp hp).elim (read p) (ih.2 p)

public theorem layout_iff : file.LocalLayout ↔ file.LayoutRead := by
  constructor
  · intro h
    obtain ⟨ps, all⟩ := groups file h
    obtain ⟨pos, reads⟩ := locations file all
    obtain ⟨ss, same, separate⟩ := h.separate
    rw [Option.some.inj (same.symm.trans pos), List.pairwise_map] at separate
    refine ⟨ps, all, separate.imp_of_mem ?_⟩
    intro a b ha hb sep
    refine ⟨sep, fun f hf k hk => ?_⟩
    have left := Page.readChunk_payloads_bounded (reads a ha) f hf
    have right := Page.readChunk_payloads_bounded (reads b hb) k hk
    rcases sep with ab | ba
    · exact .inl (left.chunkStop.trans (ab.trans right.chunkStart))
    · exact .inr (right.chunkStop.trans (ba.trans left.chunkStart))
  · rintro ⟨ps, all, separate⟩
    have here (g : Footer.RowGroup) (hg : g ∈ file.metadata.rowGroups) :
        ∃ xs, FrameTotals g xs ∧ List.Forall₂ (Matches file) g.columns xs := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      exact ⟨_, all.get hj (all.length_eq ▸ hj)⟩
    refine ⟨?_, ?_, _, (locations file all).1, List.pairwise_map.mpr (separate.imp fun h => h.1)⟩
    · intro g hg i c hc
      obtain ⟨p, pos, read, eq⟩ := columnAt file hg i hc
      obtain ⟨xs, _, pairs⟩ := here g hg
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      obtain ⟨loc, other, acc⟩ := pairs.get hi (pairs.length_eq ▸ hi)
      unfold Reads at read other
      rw [Option.some.inj (loc.symm.trans pos), read] at other
      exact eq.mpr (Except.ok.inj other ▸ acc)
    · intro g hg
      obtain ⟨_, totals, pairs⟩ := here g hg
      exact (groupTotals_iff (pairs.imp fun _ _ p => p.2.2)).mpr totals

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout
