module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Defs

/-! Separate original-frame layout for the local Snappy INT64 source. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy

open Codec.V2Plain.Layout (GroupTotals FrameTotals Separate DisjointChunks spans)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted Advertises)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)

namespace Layout

export V2Float.Layout (Covers headers definitions)

/-- Stored suffix bytes on flat V2 pages. Even a Snappy block with empty
output may have a preamble. Only its expanded lanes have zero length. -/
def suffixes (fs : List Page.Frame) : Nat :=
  (fs.map fun f => match f.value.kind with
    | .dataV2 i => f.value.compressedSize - i.definitionBytes
    | _ => 0).sum

structure Extent (layout : FlatColumn.Layout) (fs : List Page.Frame) (xs : List (Option Int64)) : Prop where
  count : (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = xs.length
  stored : storedChunkBytes fs = headers fs + definitions fs + suffixes fs
  expanded : rawChunkBytes fs = headers fs + definitions fs + 8 * (xs.filterMap id).length
  levels : 0 < definitions fs ↔ layout = .optional ∧ 0 < xs.length
  present : layout = .required → (xs.filterMap id).length = xs.length

/-- The original span and Compact chain witness is codec independent. -/
abbrev Original (l : Limits) := V2SplitInt64.Layout.Original l.toLimits

/-- Compare actual encoding use and both header-inclusive totals. -/
def framesOK (m : Footer.ColumnMetadata) (fs : List Page.Frame) : Bool :=
  letI (f : Page.Frame) : Decidable (Advertises m.encodings f) := by
    unfold Advertises
    cases f.value.kind <;> infer_instance
  fs.all (fun f => decide (Advertises m.encodings f)) &&
    m.totalCompressedSize == (storedChunkBytes fs : Int) && m.totalUncompressedSize == (rawChunkBytes fs : Int)

/-- Read the original headers, skipping bodies at their stored extents. -/
def columnOK (l : Limits) (bytes : Bytes) (start : Nat) (c : Footer.ColumnChunk) : Bool :=
  match Page.columnSpan start c.metadata with
  | none => false
  | some span =>
    match Page.readChunk l.column.framing bytes span with
    | .error _ => false
    | .ok fs => framesOK c.metadata fs

def groupsOK (l : Limits) (bytes : Bytes) (start : Nat) (gs : List Footer.RowGroup) : Bool :=
  letI (g : Footer.RowGroup) : Decidable (GroupTotals g) := by unfold GroupTotals; infer_instance
  letI : DecidableRel Separate := fun _ _ => by unfold Separate; infer_instance
  gs.all (fun g => decide (GroupTotals g) && g.columns.all (columnOK l bytes start)) &&
    match spans start gs with
    | none => false
    | some ss => decide (ss.Pairwise Separate)

/-- Additional checks after snapshot opening and positional binding. This
uses snapshot and framing limits. It does not test aggregate source caps or decode a payload. -/
def check (l : Limits) (schema : Schema) (bytes : Bytes) : Bool :=
  match Snapshot.check (Failure := Error) l.snapshot bytes with
  | .error _ => false
  | .ok s =>
    match bindLeaves s schema with
    | .error _ => false
    | .ok _ => groupsOK l bytes s.footer.start s.metadata.rowGroups

/-- Declarations compared at each original position, and disjoint local spans.
This condition is used with independent evidence that all chains exist. -/
def Geometry (l : Limits) (bytes : Bytes) (start : Nat) (gs : List Footer.RowGroup) : Prop :=
  (∀ g ∈ gs, ∀ c ∈ g.columns, ∀ p, Original l bytes start c p → Accounted c.metadata p.frames) ∧
  (∀ g ∈ gs, GroupTotals g) ∧ DisjointChunks start gs

/-- Complete ordered original chains. Sums are over the frames themselves.
Distinct chunks and every cross-chunk pair of full pages are separate. -/
def Certificate (l : Limits) (bytes : Bytes) (start : Nat) (gs : List Footer.RowGroup) : Prop :=
  ∃ ps : List (List Codec.V2Plain.Layout.Chunk),
    List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (fun c p =>
      Original l bytes start c p ∧ Accounted c.metadata p.frames) g.columns xs) gs ps ∧
    ps.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Layout

def File.Geometry {l : Limits} {r : Root} (f : File l r) : Prop :=
  Layout.Geometry l f.bytes f.footer.start f.metadata.rowGroups

def File.LocalLayout {l : Limits} {r : Root} (f : File l r) : Prop :=
  Layout.Certificate l f.bytes f.footer.start f.metadata.rowGroups

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy
