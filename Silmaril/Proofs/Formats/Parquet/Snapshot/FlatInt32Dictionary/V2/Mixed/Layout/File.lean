module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.File
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Mixed
open Snapshot.FlatInt32Dictionary.V2.Mixed.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout (ordered_layout_iff)

variable {l : Limits} (file : File l)

private abbrev DeclaredAt (g : Footer.RowGroup) (i : Fin file.fields.length) (c : Footer.ColumnChunk) : Prop :=
  ∀ chunk : Chunk, chunk.Wire l file.bytes file.footer.start file.fields[i.val] g.numRows.toNat c.metadata →
    Declared file.fields[i.val].layout g.numRows.toNat chunk c.metadata

private theorem columnAt (g : Footer.RowGroup) (hg : g ∈ file.metadata.rowGroups)
    (i : Fin file.fields.length) (c : Footer.ColumnChunk) (hc : g.columns[i.val]? = some c) :
    ∃ p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk, Page.columnSpan file.footer.start c.metadata = some p.span ∧
      Page.readChunk (framing l c.metadata) file.bytes p.span = .ok p.frames ∧
      (DeclaredAt file g i c ↔ Accounted c.metadata p.frames) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨_, chunk, loc, wire, _⟩ := file.ordered.get hj (file.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans hc)
  exact ⟨⟨chunk.span, chunk.frames⟩, wire.frames.2.2.1, read wire,
    fun h => (declared_iff wire).mp (h _ wire), fun h => declared_of_wire wire ((declared_iff wire).mpr h)⟩

public theorem layout_iff : file.LocalLayout ↔ file.LayoutRead := by
  have width (g : Footer.RowGroup) (hg : g ∈ file.metadata.rowGroups) :
      g.columns.length = file.fields.length := by
    simpa [file.shape, V2.schemaElements] using congrArg List.length (file.valid.groups g hg).2.2.1
  have eq := ordered_layout_iff file.bytes file.footer.start (framing l)
    file.metadata.rowGroups file.fields.length (DeclaredAt file) width (columnAt file)
  exact ⟨fun h => eq.mp ⟨h.columns, h.groups, h.separate⟩,
    fun h => let ⟨cs, gs, sep⟩ := eq.mpr h; ⟨cs, gs, sep⟩⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout
