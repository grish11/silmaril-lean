module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Codec.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed

/-! Ordered rows of the required/optional pair in one checked group. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.MixedPair

variable {snapshot : Snapshot.Checked} {x y : String} {framing : Page.Limits}
  {xCol xCol' : Binding snapshot ⟨x, .int32, .required⟩} {yCol yCol' : Binding snapshot ⟨y, .int32, .optional⟩}
  {group group' : Footer.RowGroup} {kx ky kx' ky' : RequiredChunk.ChunkCodec}
  {xs xs' : List Int32} {ys ys' : List (Option Int32)} {rows : List (Int32 × Option Int32)}

/-- The two physical leaves are in schema order with the specified repetition. -/
theorem Chunks.identity (h : Chunks framing xCol yCol group kx ky xs ys) :
    snapshot.metadata.schema[1]? = some xCol.leaf ∧ xCol.leaf.repetition = some .required ∧
    snapshot.metadata.schema[2]? = some yCol.leaf ∧ yCol.leaf.repetition = some .optional :=
  ⟨by simpa [h.ordinals.1] using xCol.leafAt, xCol.leafRepetition,
    by simpa [h.ordinals.2] using yCol.leafAt, yCol.leafRepetition⟩

/-- Both footer paths, codecs and signed value counts are pinned in order. -/
theorem Chunks.footer (h : Chunks framing xCol yCol group kx ky xs ys) :
    group.columns.map (fun c => (c.metadata.pathInSchema, c.metadata.codec, c.metadata.numValues)) =
      [([x], kx.id, group.numRows), ([y], ky.id, group.numRows)] := by
  obtain ⟨_, _, _, _, pos, ⟨_, _, px, _, _, cx, _, _, nx⟩, ⟨_, _, py, _, _, cy, _, _, ny⟩, _⟩ := h.columns
  simp [pos, px, py, cx, cy, nx, ny, xCol.leafName, yCol.leafName]

/-- Each full column, including nulls in the second, covers all declared rows. -/
theorem Chunks.counts (h : Chunks framing xCol yCol group kx ky xs ys) :
    (xs.length : Int) = group.numRows ∧ (ys.length : Int) = group.numRows ∧
    group.numRows = snapshot.metadata.numRows := by
  obtain ⟨_, _, _, _, _, left, right, _⟩ := h.columns
  rw [left.length, right.length, Int.toNat_of_nonneg h.nonnegative]
  exact ⟨rfl, rfl, h.fileRows.symm⟩

/-- Independent bindings and codec choices give the same two ordered columns. -/
theorem Chunks.unique (h : Chunks framing xCol yCol group kx ky xs ys)
    (k : Chunks framing xCol' yCol' group' kx' ky' xs' ys') :
    kx = kx' ∧ ky = ky' ∧ xs = xs' ∧ ys = ys' :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed.unique h k

/-- Pairing the columns suffices and gives the only possible observation. -/
theorem Chunks.rows_iff (h : Chunks framing xCol yCol group kx ky xs ys) :
    Rows framing snapshot x y rows ↔ rows = xs.zip ys :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed.rows_iff h

theorem Chunks.assemble (h : Chunks framing xCol yCol group kx ky xs ys) :
    ∃! rs, Rows framing snapshot x y rs :=
  ⟨xs.zip ys, h.rows_iff.mpr rfl, fun _ k => h.rows_iff.mp k⟩

/-- Both projections recover all slots without truncation. -/
theorem Rows.aligned (r : Rows framing snapshot x y rows) (h : Chunks framing xCol yCol group kx ky xs ys) :
    rows.map Prod.fst = xs ∧ rows.map Prod.snd = ys ∧
    (rows.length : Int) = group.numRows ∧ (rows.length : Int) = snapshot.metadata.numRows := by
  obtain ⟨_, _, _, _, _, k⟩ := r
  obtain ⟨_, _, a, b⟩ := k.unique h
  have n : (rows.length : Int) = group.numRows := by rw [← List.length_map (f := Prod.fst), a, h.counts.1]
  exact ⟨a, b, n, n.trans h.fileRows.symm⟩

/-- A null in an existing row is `some none` at the corresponding column index. -/
theorem Rows.row_at (r : Rows framing snapshot x y rows) (h : Chunks framing xCol yCol group kx ky xs ys)
    (i : Nat) (a : Int32) (b : Option Int32) :
    rows[i]? = some (a, b) ↔ xs[i]? = some a ∧ ys[i]? = some b := by
  rw [h.rows_iff.mp r, List.getElem?_zip_eq_some]

theorem Rows.unique {rs : List (Int32 × Option Int32)}
    (h : Rows framing snapshot x y rows) (k : Rows framing snapshot x y rs) : rows = rs := by
  obtain ⟨_, _, _, _, _, chunks⟩ := h
  exact (List.zip_of_prod rfl rfl).trans (chunks.rows_iff.mp k).symm

end Silmaril.Formats.Parquet.FlatColumn.Expanded.MixedPair
