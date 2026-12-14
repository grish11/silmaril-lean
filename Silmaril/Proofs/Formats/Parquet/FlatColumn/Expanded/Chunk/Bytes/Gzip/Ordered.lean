module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Thms
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
open Silmaril.Relational

variable {snapshot : Snapshot.Checked} {names : List String} {leaves : RequiredLeaves snapshot names}
  {framing : Page.Limits} {group : Footer.RowGroup} {values other : Fin names.length → List Int32}
  {rows : List (Fin names.length → Int32)}

private theorem binding_eq {selection : FlatColumn.Selection}
    (a b : FlatColumn.Binding snapshot selection) (ord : a.columnOrdinal = b.columnOrdinal) : a = b := by
  have atLeaf := a.leafAt
  rw [ord, b.leafAt] at atLeaf
  cases a; cases b; cases ord; cases Option.some.inj atLeaf; rfl

theorem leaves_unique (a b : RequiredLeaves snapshot names) : a = b := by
  have eq : a.binding = b.binding :=
    funext fun i => binding_eq _ _ ((a.ordinal i).trans (b.ordinal i).symm)
  cases a; cases b; cases eq; rfl

theorem unique (h : GzipChunks framing leaves group values) (k : GzipChunks framing leaves group other) :
    values = other := by
  obtain ⟨_, _, _, first⟩ := h
  obtain ⟨_, _, _, second⟩ := k
  funext i
  obtain ⟨_, a, left⟩ := first i
  obtain ⟨_, b, right⟩ := second i
  cases Option.some.inj (a.symm.trans b)
  exact left.unique right

theorem projections :
    GzipOrderedGroup framing leaves group rows ↔
      GzipChunks framing leaves group (fun i => rows.map (· i)) := by
  let c : Int32Columns names.length := AlignedColumns.ofRows rows
  change _ ↔ GzipChunks framing leaves group c.values
  constructor
  · rintro ⟨cols, h, same⟩
    have eq : c = cols := by unfold c; rw [same, AlignedColumns.ofRows_toRows]
    rwa [eq]
  · exact fun h => ⟨c, h, by unfold c; rw [AlignedColumns.toRows_ofRows]⟩

theorem cell (h : GzipOrderedGroup framing leaves group rows) (k : GzipChunks framing leaves group values)
    (i : Fin names.length) (r : Nat) (hr : r < rows.length) :
    (values i)[r]? = some (rows[r] i) := by
  obtain ⟨cols, chunks, rfl⟩ := h
  have bound : r < (cols.values i).length := by
    rw [cols.length_eq, ← AlignedColumns.length_toRows cols]
    exact hr
  rw [unique k chunks, List.getElem?_eq_getElem bound, WholeFile.Ordered.toRows_cell cols r hr i]

theorem parts {groups : List Footer.RowGroup}
    (chunks : ∀ g ∈ groups, ∃ vs, GzipChunks framing leaves g vs)
    (assemble : ∀ g vs, GzipChunks framing leaves g vs → ∃ rs, GzipOrderedGroup framing leaves g rs) :
    ∃ ps, List.Forall₂ (GzipOrderedGroup framing leaves) groups ps := by
  induction groups with
  | nil => exact ⟨[], .nil⟩
  | cons g gs ih =>
    obtain ⟨vs, h⟩ := chunks g List.mem_cons_self
    obtain ⟨rs, head⟩ := assemble g vs h
    obtain ⟨ps, tail⟩ := ih (fun g' mem => chunks g' (List.mem_cons_of_mem _ mem))
    exact ⟨rs :: ps, .cons head tail⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered
