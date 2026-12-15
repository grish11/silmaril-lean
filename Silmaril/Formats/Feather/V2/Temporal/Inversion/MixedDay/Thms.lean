module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.MixedDay.Schema

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Inversion.MixedDay

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.MixedDay (Storage)
open Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay

variable {limits : Limits} {s : KBytes} {storage : List MixedFlat.Timestamp.Field}

/-- Recover the schema message, including every positional DAY unit slot. -/
theorem schema_message {sch : SchemaReader.Schema}
    (little : sch.endianness = .little) (supported : List.Forall₂ Storage sch.fields storage)
    (read : SchemaReader.readMessage limits s = .ok sch) : SchemaMessage limits s sch :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.MixedDay.schema_message little supported read

/-- Recover the duplicate logical schema and ordered signed block vector. -/
theorem footer {f : SchemaReader.FileFooter} (little : f.schema.endianness = .little)
    (supported : List.Forall₂ Storage f.schema.fields storage)
    (read : SchemaReader.readFileFooter limits s = .ok f) : Nonempty (FooterAt limits s f) :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.MixedDay.footer little supported read

end Silmaril.Formats.Feather.V2.Temporal.Inversion.MixedDay
