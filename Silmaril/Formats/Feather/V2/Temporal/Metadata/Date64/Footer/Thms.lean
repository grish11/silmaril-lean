module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Footer.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Footer.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64

open Arrow

/-- Read the normalized logical field and every signed block in footer order. -/
theorem read_footer {limits : Limits} {s : KBytes} {name : String} {blocks : List FileBlock}
    (w : FooterAt limits s name blocks) :
    SchemaReader.readFileFooter limits s = .ok ⟨schema name, blocks⟩ :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.read_footer w

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64
