module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Defs
public import Silmaril.Formats.Parquet.PageBody.Table.Defs

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

/-- Interpret the given header and source payload at the selected repetition.
These are the page witnesses inside the respective byte-bound chunk relations. -/
@[expose] def FrameSlots (layout : FlatColumn.Layout) (codec : Int) (source : Bytes)
    (frame : Page.Frame) (slots : List (Option Int32)) : Prop :=
  match layout with
  | .required => FlatColumn.Expanded.FramePage PageBody.table codec source frame slots
  | .optional => FlatColumn.Expanded.OptionalChunk.FramePage PageBody.table codec source frame slots

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
