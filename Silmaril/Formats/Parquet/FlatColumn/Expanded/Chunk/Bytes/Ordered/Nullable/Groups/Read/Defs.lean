module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32

/-- Success observation of the two V2 chunk readers. The checked binding
selects the layout and column ordinal. The footer supplies the remaining
chunk inputs. Missing selections and read errors have no observation. -/
@[expose] def readAt {ε : Type} (C : PageBody.Checked PageBody.table ε)
    (limits : ScalarPage.Limits) (framing : Page.Limits)
    {snapshot : Snapshot.Checked} {name : String} {layout : Layout}
    (b : Binding snapshot ⟨name, .int32, layout⟩) (j : Nat) : Option (List (Option Int32)) := do
  let g ← snapshot.groupAt j
  let c ← g.columns[b.columnOrdinal]?
  let s ← Page.columnSpan snapshot.footer.start c.metadata
  match layout with
  | .required => (readRequiredV2Chunk C limits framing c.metadata.codec snapshot.bytes s g.numRows.toNat).toOption
  | .optional => (OptionalChunk.readChunk C limits framing c.metadata.codec snapshot.bytes s g.numRows.toNat).toOption

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32
