module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups

/-! Uniqueness, exact boundaries and complete projections in footer order. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32

variable {snapshot : Snapshot.Checked} {names : List String} {framing : Page.Limits}
  {leaves other : Leaves snapshot names} {parts parts' : List (List (Row names.length))}
  {rows rows' : List (Row names.length)}

/-- Cross-group separation covers every witnessed source span. -/
theorem Column.span_mem {name : String} {layout : Layout} {b : Binding snapshot ⟨name, .int32, layout⟩}
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {s : Footer.Span} {codec : RequiredChunk.ChunkCodec}
    {xs : List (Option Int32)} (h : Column framing g c s codec xs layout b)
    (pos : g.columns[b.columnOrdinal]? = some c) : s ∈ groupSpans snapshot g :=
  List.mem_filterMap.mpr ⟨c, List.mem_of_getElem? pos, h.facts.1⟩

theorem GroupOrder.disjoint (h : GroupOrder snapshot)
    (j k : Fin snapshot.metadata.rowGroups.length) (lt : j < k)
    {s t : Footer.Span} (hs : s ∈ groupSpans snapshot snapshot.metadata.rowGroups[j.val])
    (ht : t ∈ groupSpans snapshot snapshot.metadata.rowGroups[k.val]) :
    s.stop ≤ t.start ∨ t.stop ≤ s.start :=
  (List.pairwise_iff_getElem.mp h.separate j.val k.val j.isLt k.isLt lt) s hs t ht

/-- There is exactly one part per checked footer ordinal. -/
theorem Ordered.group (h : Ordered framing leaves parts rows) (j : Fin snapshot.metadata.rowGroups.length) :
    let g := snapshot.metadata.rowGroups[j.val]
    snapshot.groupAt j.val = some g ∧ GroupRows framing leaves g (parts[j.val]'(h.groups.length_eq ▸ j.isLt)) :=
  ⟨h.footer.indexed j, h.groups.get j.isLt (h.groups.length_eq ▸ j.isLt)⟩

/-- Each named chunk declares the witnessed codec and the full signed
slot count, even when the same leaf uses another codec in another group. -/
theorem Ordered.column (h : Ordered framing leaves parts rows) (j : Fin snapshot.metadata.rowGroups.length)
    {cs : Fin names.length → RequiredChunk.ChunkCodec} {vs : Fin names.length → List (Option Int32)}
    (k : GroupChunks framing other snapshot.metadata.rowGroups[j.val] cs vs) (i : Fin names.length) :
    (snapshot.metadata.rowGroups[j.val].columns[i.val]?).map
      (fun c => (c.metadata.pathInSchema, c.metadata.codec, c.metadata.numValues)) =
      some ([names[i.val]], (cs i).id, ((vs i).length : Int)) := by
  rw [k.length i, Int.toNat_of_nonneg (h.footer.declared.2 _ (List.getElem_mem j.isLt))]
  exact k.footer i

/-- The outer option distinguishes a null slot from a missing row.
The independent chunk witnesses may use a different schema binding. -/
theorem Ordered.cell (h : Ordered framing leaves parts rows) (j : Fin snapshot.metadata.rowGroups.length)
    {cs : Fin names.length → RequiredChunk.ChunkCodec} {vs : Fin names.length → List (Option Int32)}
    (k : GroupChunks framing other snapshot.metadata.rowGroups[j.val] cs vs) (i : Fin names.length) (r : Nat) :
    (vs i)[r]? = (parts[j.val]'(h.groups.length_eq ▸ j.isLt))[r]?.map (· i) := by
  rw [← (h.group j).2.aligned k i, List.getElem?_map]

theorem Ordered.projection (h : Ordered framing leaves parts rows) (i : Fin names.length) :
    rows.map (· i) = (parts.map (fun part => part.map (· i))).flatten := by
  rw [h.ordered, List.map_flatten]

/-- No group is skipped or truncated. Nulls contribute to the signed totals. -/
theorem Ordered.counts (h : Ordered framing leaves parts rows) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
    (rows.length : Int) = snapshot.metadata.numRows := by
  rw [h.ordered, h.footer.declared.1]
  exact RequiredChunk.groupCounts h.groups (fun _ _ k => k.length) h.footer.declared.2

theorem Ordered.unique (h : Ordered framing leaves parts rows) (k : Ordered framing other parts' rows') :
    parts = parts' ∧ rows = rows' :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.unique h k

/-- Independent chunks at every position suffice to assemble unique group boundaries and rows. -/
theorem Ordered.assemble (footer : GroupOrder snapshot)
    (chunks : ∀ g ∈ snapshot.metadata.rowGroups, ∃ cs vs, GroupChunks framing leaves g cs vs) :
    ∃! ps, Ordered framing leaves ps ps.flatten := by
  obtain ⟨ps, ok⟩ :=
    Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.assembleParts chunks
  have h : Ordered framing leaves ps ps.flatten := ⟨footer, ok, rfl⟩
  exact ⟨ps, h, fun _ k => (k.unique h).1⟩

theorem Rows.singleton (h : Rows framing snapshot names rows) :
    ∃ ls : Leaves snapshot names, Ordered framing ls [rows] rows :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.singleton h

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32
