module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable

/-! Complete nullable row projections in schema order for one row group. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32

variable {snapshot : Snapshot.Checked} {names : List String} {framing : Page.Limits}
  {leaves other : Leaves snapshot names} {g g' : Footer.RowGroup}
  {codecs codecs' : Fin names.length → RequiredChunk.ChunkCodec}
  {values values' : Fin names.length → List (Option Int32)} {rows rs : List (Row names.length)}

/-- Schema position i+1 fixes the physical leaf and its repetition. -/
theorem Leaves.identity (ls : Leaves snapshot names) (i : Fin names.length) :
    snapshot.metadata.schema[i.val + 1]? = some (ls.binding i).leaf ∧
    (ls.binding i).leaf.name = names[i.val] ∧ (ls.binding i).leaf.physicalType = some .int32 ∧
    (ls.binding i).leaf.repetition = some (ls.layout i).repetition :=
  ⟨by simpa only [ls.ordinal] using (ls.binding i).leafAt,
    (ls.binding i).leafName, (ls.binding i).leafPhysical, (ls.binding i).leafRepetition⟩

/-- Even the ordered list of names is determined by the snapshot. -/
theorem Leaves.schema_order (ls : Leaves snapshot names) :
    snapshot.metadata.schema.tail.map (·.name) = names :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.schema_order ls

theorem Leaves.layouts_eq (a b : Leaves snapshot names) : a.layout = b.layout :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.layouts_eq a b

/-- The two byte relations share the same metadata and count guarantees. -/
theorem Column.facts {name : String} {layout : Layout} {b : Binding snapshot ⟨name, .int32, layout⟩}
    {c : Footer.ColumnChunk} {s : Footer.Span} {codec : RequiredChunk.ChunkCodec} {xs : List (Option Int32)}
    (h : Column framing g c s codec xs layout b) :
    Page.columnSpan snapshot.footer.start c.metadata = some s ∧
    PlainInt32Metadata codec.id name g c ∧ xs.length = g.numRows.toNat ∧
    (layout = .required → ∃ vs : List Int32, xs = vs.map some) :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.column_facts h

/-- Footer ordinal i pins the path, codec and signed slot count. -/
theorem GroupChunks.footer (h : GroupChunks framing leaves g codecs values) (i : Fin names.length) :
    (g.columns[i.val]?).map (fun c => (c.metadata.pathInSchema, c.metadata.codec, c.metadata.numValues)) =
      some ([names[i.val]], (codecs i).id, g.numRows) := by
  obtain ⟨_, _, cols⟩ := h.columns
  obtain ⟨_, pos, k⟩ := cols i
  obtain ⟨path, _, _, pin, _, _, count⟩ := k.facts.2.1
  simp [pos, path, pin, count]

theorem GroupChunks.length (h : GroupChunks framing leaves g codecs values) (i : Fin names.length) :
    (values i).length = g.numRows.toNat := by
  obtain ⟨_, _, cols⟩ := h.columns
  obtain ⟨_, _, k⟩ := cols i
  exact k.facts.2.2.1

theorem GroupChunks.required (h : GroupChunks framing leaves g codecs values) (i : Fin names.length)
    (req : leaves.layout i = .required) : ∃ xs : List Int32, values i = xs.map some := by
  obtain ⟨_, _, cols⟩ := h.columns
  obtain ⟨_, _, k⟩ := cols i
  exact k.facts.2.2.2 req

theorem GroupChunks.unique (h : GroupChunks framing leaves g codecs values)
    (k : GroupChunks framing other g codecs' values') : codecs = codecs' ∧ values = values' :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.group_unique h k

theorem GroupRows.unique (h : GroupRows framing leaves g rows) (k : GroupRows framing other g rs) :
    rows = rs :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.group_rows_unique h k

theorem GroupRows.aligned (r : GroupRows framing leaves g rows) (h : GroupChunks framing other g codecs values) :
    ∀ i, rows.map (· i) = values i := by
  obtain ⟨_, k⟩ := r
  exact congrFun (k.unique h).2

theorem GroupRows.length (r : GroupRows framing leaves g rows) : rows.length = g.numRows.toNat := by
  obtain ⟨_, k⟩ := r
  simpa only [List.length_map] using k.length ⟨0, leaves.nonempty⟩

theorem GroupChunks.assemble (h : GroupChunks framing leaves g codecs values) :
    ∃! rs, GroupRows framing leaves g rs := by
  obtain ⟨rs, proj⟩ := Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.projections h.length
  have ok : GroupRows framing leaves g rs := ⟨codecs, by rwa [proj]⟩
  exact ⟨rs, ok, fun _ k => k.unique ok⟩

theorem Chunks.groupChunks (h : Chunks framing leaves g codecs values) :
    GroupChunks framing leaves g codecs values := ⟨h.width, h.columns⟩

theorem Chunks.footer (h : Chunks framing leaves g codecs values) (i : Fin names.length) :
    (g.columns[i.val]?).map (fun c => (c.metadata.pathInSchema, c.metadata.codec, c.metadata.numValues)) =
      some ([names[i.val]], (codecs i).id, g.numRows) :=
  h.groupChunks.footer i

theorem Chunks.length (h : Chunks framing leaves g codecs values) (i : Fin names.length) :
    (values i).length = g.numRows.toNat :=
  h.groupChunks.length i

/-- Null slots contribute to the signed total just like present slots. -/
theorem Chunks.counts (h : Chunks framing leaves g codecs values) (i : Fin names.length) :
    ((values i).length : Int) = g.numRows ∧ ((values i).length : Int) = snapshot.metadata.numRows := by
  rw [h.length i, Int.toNat_of_nonneg h.nonnegative, h.fileRows]
  exact ⟨rfl, rfl⟩

theorem Chunks.required (h : Chunks framing leaves g codecs values) (i : Fin names.length)
    (req : leaves.layout i = .required) : ∃ xs : List Int32, values i = xs.map some :=
  h.groupChunks.required i req

/-- In a singleton group, existing ordered required witnesses supply all the
nullable projections without any new page or codec evidence. -/
theorem Chunks.of_required {ls : RequiredChunk.RequiredLeaves snapshot names}
    {cs : RequiredChunk.ChunkCodecs names.length} {vs : Fin names.length → List Int32}
    (h : RequiredChunk.CodecChunks cs framing ls g vs)
    (groups : snapshot.metadata.rowGroups = [g]) (atGroup : snapshot.groupAt 0 = some g)
    (nonnegative : 0 ≤ g.numRows) (fileRows : snapshot.metadata.numRows = g.numRows) :
    Chunks framing (Leaves.ofRequired ls) g (cs g) (fun i => (vs i).map some) := by
  obtain ⟨width, spans, disjoint, cols⟩ := h
  refine ⟨groups, atGroup, nonnegative, fileRows, width, spans, disjoint, fun i => ?_⟩
  obtain ⟨c, pos, k⟩ := cols i
  exact ⟨c, pos, vs i, rfl, k⟩

/-- Bindings, groups and codec assignments may be supplied independently. -/
theorem Chunks.unique (h : Chunks framing leaves g codecs values)
    (k : Chunks framing other g' codecs' values') : codecs = codecs' ∧ values = values' := by
  cases Option.some.inj (h.groupAt.symm.trans k.groupAt)
  exact h.groupChunks.unique k.groupChunks

theorem Rows.unique (h : Rows framing snapshot names rows) (k : Rows framing snapshot names rs) :
    rows = rs := by
  obtain ⟨_, _, _, a⟩ := h
  obtain ⟨_, _, _, b⟩ := k
  cases Option.some.inj (a.groupAt.symm.trans b.groupAt)
  exact GroupRows.unique ⟨_, a.groupChunks⟩ ⟨_, b.groupChunks⟩

/-- The witnessed columns determine exactly one row list. -/
theorem Chunks.assemble (h : Chunks framing leaves g codecs values) :
    ∃! rs, Rows framing snapshot names rs := by
  obtain ⟨rs, r, _⟩ := h.groupChunks.assemble
  have ok : Rows framing snapshot names rs := ⟨leaves, g, codecs, by rwa [funext (r.aligned h.groupChunks)]⟩
  exact ⟨rs, ok, fun _ k => k.unique ok⟩

/-- Every projection recovers the full column, including all nulls. -/
theorem Rows.aligned (r : Rows framing snapshot names rows) (h : Chunks framing leaves g codecs values) :
    ∀ i, rows.map (· i) = values i := by
  obtain ⟨_, _, _, k⟩ := r
  exact congrFun (k.unique h).2

theorem Rows.counts (r : Rows framing snapshot names rows) (h : Chunks framing leaves g codecs values) :
    (rows.length : Int) = g.numRows ∧ (rows.length : Int) = snapshot.metadata.numRows := by
  simpa only [← r.aligned h, List.length_map] using h.counts ⟨0, leaves.nonempty⟩

/-- The outer option distinguishes a null slot from an out-of-range index. -/
theorem Rows.cell (r : Rows framing snapshot names rows) (h : Chunks framing leaves g codecs values)
    (i : Fin names.length) (j : Nat) : (values i)[j]? = rows[j]?.map (· i) := by
  rw [← r.aligned h i, List.getElem?_map]

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32
