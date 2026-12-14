module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Day.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Day

open Arrow

theorem read_schema {limits : Limits} {s : KBytes} {name : String} (w : SchemaMessage limits s name) :
    SchemaReader.readMessage limits s = .ok (schema name) :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Day.read_schema w

theorem read_footer {limits : Limits} {s : KBytes} {name : String} {blocks : List FileBlock}
    (w : FooterAt limits s name blocks) :
    SchemaReader.readFileFooter limits s = .ok ⟨schema name, blocks⟩ :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Day.read_footer w

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Day
