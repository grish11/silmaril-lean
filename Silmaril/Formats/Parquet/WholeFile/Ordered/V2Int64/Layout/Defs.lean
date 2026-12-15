module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs

/-! Additional layout checks for independently witnessed flat INT64 delta files. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64

open Codec.V2Plain.Layout (GroupTotals FrameTotals Framed Separate spans)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

namespace Layout

/-- Inclusion of used tags. Every admitted chunk has a data page.
Positive optional slot counts use RLE even when every slot is null. -/
def Covers (layout : FlatColumn.Layout) (rows : Nat) (codes : List Int) : Prop :=
  5 ∈ codes ∧ (layout = .optional → 0 < rows → 3 ∈ codes)

def Declared (layout : FlatColumn.Layout) (rows : Nat) (m : Footer.ColumnMetadata) : Prop :=
  Covers layout rows m.encodings ∧ m.totalUncompressedSize = m.totalCompressedSize

/-- Compare the declarations at each original position and both row-group sums. -/
def groupOK (schema : Schema) (g : Footer.RowGroup) : Bool :=
  letI : Decidable (GroupTotals g) := by unfold GroupTotals; infer_instance
  g.columns.length == schema.width && decide (GroupTotals g) &&
    (List.finRange schema.width).all fun i =>
      match g.columns[i.val]? with
      | none => false
      | some c =>
        letI : Decidable (Declared (schema.kind i).2 g.numRows.toNat c.metadata) := by
          unfold Declared Covers; infer_instance
        decide (Declared (schema.kind i).2 g.numRows.toNat c.metadata)

/-- Compare all local spans, including distinct positions with identical offsets. -/
def footerOK (schema : Schema) (start : Nat) (gs : List Footer.RowGroup) : Bool :=
  letI : DecidableRel Separate := fun _ _ => by unfold Separate; infer_instance
  gs.all (groupOK schema) &&
    match spans start gs with
    | none => false
    | some ss => decide (ss.Pairwise Separate)

/-- Run just the additional footer checks on the original snapshot.
Their equivalence to page accounting requires independent V2Int64.File evidence. -/
def check (l : Limits) (schema : Schema) (bytes : Bytes) : Bool :=
  match Snapshot.check (Failure := Error) l.snapshot bytes with
  | .error _ => false
  | .ok s =>
    match bindLeaves s schema with
    | .error _ => false
    | .ok _ => footerOK schema s.footer.start s.metadata.rowGroups

/-- A positive data-section interval and its complete independent Compact chain. -/
def Original (l : Limits) (bytes : Bytes) (start : Nat) (c : Footer.ColumnChunk)
    (p : Codec.V2Plain.Layout.Chunk) : Prop :=
  Framed l.column.framing bytes start c p ∧
    4 ≤ p.span.start ∧ p.span.start < p.span.stop ∧ p.span.stop ≤ start ∧ p.frames ≠ []

end Layout

/-- Account for complete original frames, in group and leaf order. Separation
is an extra local-file restriction on distinct chunks, including their headers. -/
def File.LocalLayout {l : Limits} (file : File l) : Prop :=
  ∃ ps : List (List Codec.V2Plain.Layout.Chunk),
    List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (fun c p =>
      Layout.Original l file.bytes file.footer.start c p ∧ Accounted c.metadata p.frames) g.columns xs)
      file.metadata.rowGroups ps ∧
    ps.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
