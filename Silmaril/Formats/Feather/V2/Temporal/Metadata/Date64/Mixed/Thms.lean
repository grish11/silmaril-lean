module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed

open Arrow

theorem read_schema {limits : Limits} {s : KBytes} {schema : SchemaReader.Schema}
    (w : SchemaMessage limits s schema) :
    SchemaReader.readMessage limits s = .ok schema :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.read_schema w

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed
