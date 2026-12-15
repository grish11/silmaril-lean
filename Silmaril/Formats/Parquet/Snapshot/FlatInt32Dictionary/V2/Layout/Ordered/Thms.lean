module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout

open WholeFile.Ordered.Codec.V2Plain.Layout (Chunk GroupTotals FrameTotals Separate DisjointChunks)

/-- A flat raw definition section has bytes precisely for positive optional slot counts. -/
theorem levels {defs : Bytes} {n : Nat} {mask : List Bool} {layout : FlatPage.Layout}
    (w : FlatPage.MaskWire layout n defs mask) :
    0 < defs.length ↔ layout = .optional ∧ 0 < n :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.levels w

/-- Lift a declaration test equivalent to original-frame accounting at each
ordinal. The argument does not depend on a physical type or a dictionary. -/
theorem ordered_layout_iff (bytes : Bytes) (start : Nat) (budget : Footer.ColumnMetadata → Page.Limits)
    (gs : List Footer.RowGroup) (n : Nat)
    (decl : Footer.RowGroup → Fin n → Footer.ColumnChunk → Prop)
    (width : ∀ g ∈ gs, g.columns.length = n)
    (column : ∀ g ∈ gs, ∀ (i : Fin n) c, g.columns[i.val]? = some c →
      ∃ p : Chunk, Page.columnSpan start c.metadata = some p.span ∧
        Page.readChunk (budget c.metadata) bytes p.span = .ok p.frames ∧
        (decl g i c ↔ Accounted c.metadata p.frames)) :
    ((∀ g ∈ gs, ∀ (i : Fin n) c, g.columns[i.val]? = some c → decl g i c) ∧
      (∀ g ∈ gs, GroupTotals g) ∧ DisjointChunks start gs) ↔
    ∃ ps : List (List Chunk),
      List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (fun c p =>
        Page.columnSpan start c.metadata = some p.span ∧
        Page.readChunk (budget c.metadata) bytes p.span = .ok p.frames ∧
        Accounted c.metadata p.frames) g.columns xs) gs ps ∧
      ps.flatten.Pairwise (fun a b => Separate a.span b.span ∧
        ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.ordered_layout_iff
    bytes start budget gs n decl width column

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout
