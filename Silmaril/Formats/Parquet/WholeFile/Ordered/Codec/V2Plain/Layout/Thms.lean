module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

namespace Layout

/-- Checked chunk spans have positive width. Separation excludes
exactly the bytes in the intersection of their half-open intervals. -/
theorem separate_iff {a b : Footer.Span} (ha : a.start < a.stop) (hb : b.start < b.stop) :
    Separate a b ↔ ¬ ∃ i, a.start ≤ i ∧ i < a.stop ∧ b.start ≤ i ∧ i < b.stop :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.separate_iff ha hb

theorem disjoint_iff {start : Nat} {groups : List Footer.RowGroup} {ss : List Footer.Span}
    (located : spans start groups = some ss) : DisjointChunks start groups ↔ ss.Pairwise Separate := by
  simp [DisjointChunks, located]

/-- With exact original chunk sizes, comparing the two footer sums
is equivalent to counting every framed page, regardless of placement. -/
theorem groupTotals_iff {limits : Page.Limits} {source : Bytes} {footerStart : Nat}
    {g : Footer.RowGroup} {ps : List Chunk}
    (w : List.Forall₂ (Framed limits source footerStart) g.columns ps)
    (exact : ∀ c ∈ g.columns, Sizes.ExactExpanded limits source footerStart c.metadata) :
    GroupTotals g ↔ FrameTotals g ps :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.groupTotals_iff w exact

end Layout

open Silmaril.Relational
open Ordered.V2Plain.Binary (batch)
open Ordered.V2Plain.Binary.Writer (Bounds)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

variable {limits : Int32ByteArrayGroup.Limits}

/-- Native chunk reads recover the group totals and disjoint original
page extents, including all headers and unrequested chunks. -/
theorem File.layout_read (file : File limits) (layout : file.LocalLayout) : file.LayoutRead :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.layout_read file layout

/-- Account for the complete physical source once, then project
positionally, with one checked native IPC batch per footer group. -/
theorem File.layout_ipc (file : File limits) (layout : file.LocalLayout) (q : Scan.Projection file.schema)
    {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} (caps : Bounds ipc q file.groups) :
    let bytes := Ordered.V2Plain.Binary.Writer.wire q file.groups
    let fields := Ordered.V2Plain.Binary.schema q
    let batches := file.groups.map (batch q)
    file.LayoutRead ∧ file.Accounted ∧ Ordered.Codec.readFile limits file.bytes = .ok file.denote ∧
      emit ipc fields batches = .ok bytes ∧ Readback ipc fields batches bytes :=
  ⟨file.layout_read layout, file.accounted_ipc layout.chunks q caps⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
