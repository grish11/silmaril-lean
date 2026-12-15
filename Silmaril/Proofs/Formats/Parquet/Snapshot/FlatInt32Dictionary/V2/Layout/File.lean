module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.File
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Thms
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

open DictionaryChunk.V2.Fallback (Data ColumnWire)

variable {l : Snapshot.FlatInt32Dictionary.Limits} (file : Snapshot.FlatInt32Dictionary.V2.Fallback.File l)

private abbrev Reads (p : Chunk) : Prop :=
  Page.readChunk l.dictionary.page file.bytes p.span = .ok p.frames

private abbrev Matches (c : Footer.ColumnChunk) (p : Chunk) : Prop :=
  Page.columnSpan file.footer.start c.metadata = some p.span ∧ Reads file p ∧ Accounted c.metadata p.frames

private abbrev Groups (gs : List Footer.RowGroup) (ps : List (List Chunk)) : Prop :=
  List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (Matches file) g.columns xs) gs ps

private abbrev DeclaredAt (g : Footer.RowGroup) (i : Fin file.fields.length) (c : Footer.ColumnChunk) : Prop :=
  ∀ span d bs, ColumnWire l.dictionary file.bytes file.footer.start file.fields[i.val] g.numRows.toNat
    c.metadata span d bs → Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Declared
      file.fields[i.val].layout g.numRows.toNat bs c.metadata

-- The ordinal supplies at least one wire. Any other wire there has the
-- same span and original frames by determinism, even if its caches differ.
private theorem columnAt {g : Footer.RowGroup} (hg : g ∈ file.metadata.rowGroups)
    (i : Fin file.fields.length) {c : Footer.ColumnChunk} (hc : g.columns[i.val]? = some c) :
    ∃ p : Chunk, Page.columnSpan file.footer.start c.metadata = some p.span ∧ Reads file p ∧
      (DeclaredAt file g i c ↔ Accounted c.metadata p.frames) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨_, span, d, bs, loc, wire, _⟩ := file.ordered.get hj (file.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans hc)
  have pos := (DictionaryChunk.read_admitted (DictionaryChunk.V2.Fallback.read_wire wire)).interval
  have read := Page.HeaderWire.readChunk_dictionary wire.first.frames
  refine ⟨⟨span, d.frame :: bs.map Data.frame⟩, pos, read,
    fun h => (Fallback.Layout.declared_iff wire).mp (h _ _ _ wire), ?_⟩
  exact fun acc => Fallback.Layout.declared_of_wire wire ((Fallback.Layout.declared_iff wire).mpr acc)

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

public theorem fallback_layout_iff : file.LocalLayout ↔ file.LayoutRead := by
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

-- On the original profile there is always an indexed page.
public theorem layout_iff (file : File l) : file.LocalLayout ↔ file.LayoutRead := by
  change file.LocalLayout ↔ (Fallback.embed file).LayoutRead
  rw [← fallback_layout_iff]
  constructor
  · intro h
    refine ⟨?_, h.groups, h.separate⟩
    intro g hg i c hc span d bs _
    obtain ⟨⟨plain, ids, levels⟩, size⟩ := h.columns g hg i c hc
    exact ⟨⟨plain, fun _ _ => ids, levels⟩, size⟩
  · intro h
    refine ⟨?_, h.groups, h.separate⟩
    intro g hg i c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨_, span, d, bs, loc, wire, _⟩ := file.ordered.get hj (file.ordered.length_eq ▸ hj) i
    cases Option.some.inj (loc.symm.trans hc)
    obtain ⟨⟨plain, ids, levels⟩, size⟩ := h.columns _ hg i _ hc _ _ _ (DictionaryChunk.V2.Fallback.of_indexed wire)
    obtain ⟨b, mem⟩ := List.exists_mem_of_ne_nil bs wire.nonempty
    exact ⟨⟨plain, ids b (List.mem_map_of_mem mem), levels⟩, size⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout
