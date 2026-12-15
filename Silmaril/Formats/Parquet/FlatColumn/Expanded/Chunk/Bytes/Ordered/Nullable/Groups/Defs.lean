module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs

/-! Ordered groups of independently witnessed required and optional INT32 chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32

/-- Each admitted column contributes its exact checked span. -/
def groupSpans (snapshot : Snapshot.Checked) (g : Footer.RowGroup) : List Footer.Span :=
  g.columns.filterMap fun c => Page.columnSpan snapshot.footer.start c.metadata

/-- Disjointness between groups is an additional profile condition.
Footer validation alone checks individual intervals. -/
structure GroupOrder (snapshot : Snapshot.Checked) : Prop where
  indexed : ∀ j : Fin snapshot.metadata.rowGroups.length,
    snapshot.groupAt j.val = some snapshot.metadata.rowGroups[j.val]
  declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
    ∀ g ∈ snapshot.metadata.rowGroups, 0 ≤ g.numRows
  separate : snapshot.metadata.rowGroups.Pairwise fun g h =>
    ∀ s ∈ groupSpans snapshot g, ∀ t ∈ groupSpans snapshot h, s.stop ≤ t.start ∨ t.stop ≤ s.start

/-- Bind the ordered schema once. Keep every group's full row list and
concatenate those lists in footer order. Codecs are pinned per chunk. -/
structure Ordered {snapshot : Snapshot.Checked} {names : List String} (framing : Page.Limits)
    (leaves : Leaves snapshot names) (parts : List (List (Row names.length))) (rows : List (Row names.length)) :
    Prop where
  footer : GroupOrder snapshot
  groups : List.Forall₂ (GroupRows framing leaves) snapshot.metadata.rowGroups parts
  ordered : rows = parts.flatten

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32
