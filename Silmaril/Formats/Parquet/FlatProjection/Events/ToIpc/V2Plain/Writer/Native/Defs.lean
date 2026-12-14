module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection

/-- The independent schema and ordered record frames followed by IPC EOS. -/
def ipcWire {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing) : KBytes :=
  p.schemaFrame ++ (List.ofFn p.recordFrame).foldr (· ++ ·) Arrow.StreamWriter.eos

end Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection
