module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Footer.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Footer.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed

open Arrow

/-- Read the normalized logical fields and every signed block in footer order. -/
theorem read_footer {limits : Limits} {s : KBytes} {logical : SchemaReader.Schema} {blocks : List FileBlock}
    (w : FooterAt limits s logical blocks) :
    SchemaReader.readFileFooter limits s = .ok ⟨logical, blocks⟩ :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.read_footer w

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed
