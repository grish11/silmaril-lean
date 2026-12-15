module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.MixedDay.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay

open Arrow

theorem read_schema {limits : Limits} {s : KBytes} {schema : SchemaReader.Schema}
    (w : SchemaMessage limits s schema) :
    SchemaReader.readMessage limits s = .ok schema :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.MixedDay.read_schema w

theorem read_footer {limits : Limits} {s : KBytes} {footer : SchemaReader.FileFooter}
    (w : FooterAt limits s footer) :
    SchemaReader.readFileFooter limits s = .ok footer :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.MixedDay.read_footer w

end Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay
