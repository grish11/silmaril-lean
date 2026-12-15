module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64

open Arrow

/-- Resolve an omitted or explicitly stored MILLISECOND at the sole DATE field. -/
theorem read_schema {limits : Limits} {s : KBytes} {name : String} (w : SchemaMessage limits s name) :
    SchemaReader.readMessage limits s = .ok (schema name) :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.read_schema w

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64
