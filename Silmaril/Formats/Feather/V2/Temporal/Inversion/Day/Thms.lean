module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Day.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Inversion.Day

open Arrow Metadata.Day

/-- The single nullable field occupies position zero. A normalized DAY
requires a stored unit word, since omission means MILLISECOND. -/
theorem schema_iff {limits : Limits} {s : KBytes} {name : String} :
    SchemaReader.readMessage limits s = .ok (schema name) ↔ SchemaMessage limits s name :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Day.schema_message, read_schema⟩

/-- Recover the same DATE32 schema and the entire ordered block vector. -/
theorem footer_iff {limits : Limits} {s : KBytes} {name : String} {blocks : List FileBlock} :
    SchemaReader.readFileFooter limits s = .ok ⟨schema name, blocks⟩ ↔
      Nonempty (FooterAt limits s name blocks) :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Day.footer, fun ⟨w⟩ => read_footer w⟩

end Silmaril.Formats.Feather.V2.Temporal.Inversion.Day
