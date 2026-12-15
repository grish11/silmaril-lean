module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Record

/-! Checked decoding of a delimited, uncompressed nullable DATE64
record. Schema and physical membership are independent premises.
These results concern DateBatch, without a footer or file traversal. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64

open Arrow

variable {limits : Limits} {sch msg body : KBytes} {name : String} {xs : Millis}

/-- The ordered civil dates correspond exactly to whole signed days
and nulls in the independently witnessed record. -/
theorem decode_iff (schema : Metadata.Date64.SchemaMessage limits sch name)
    (w : RecordAt limits msg body xs) (ds : DateValues.Column) :
    DateBatch.decode limits sch msg body = .ok ds ↔ List.Forall₂ CivilSlot xs ds :=
  Proofs.Formats.Feather.V2.Temporal.Date64.decode_iff schema w ds

/-- Within the physical profile, divisibility of every present word is
necessary and sufficient. A masked word still occupies eight bytes. -/
theorem accepted_iff (schema : Metadata.Date64.SchemaMessage limits sch name)
    (w : RecordAt limits msg body xs) :
    (∃ ds, DateBatch.decode limits sch msg body = .ok ds) ↔ WholeDays xs :=
  Proofs.Formats.Feather.V2.Temporal.Date64.accepted_iff schema w

/-- The observed dates recover signed milliseconds and null positions. -/
theorem recover {ds : DateValues.Column} (h : List.Forall₂ CivilSlot xs ds) :
    ds.map (fun d => d.bind DateInterop.Date64.ofCivil?) = xs :=
  Proofs.Formats.Feather.V2.Temporal.Date64.recover h

end Silmaril.Formats.Feather.V2.Temporal.Date64
