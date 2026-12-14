module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

/-- At EOS, a nonempty request with independent codec-0 V2 PLAIN INT32
witnesses at every position agrees with their one-batch trace on the
ordered schema, all typed nullable rows and termination. -/
theorem readAll_int32_equivalent {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes}
    {ordinals : Array Nat} (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (eos : (checked.trace limits).termination = .eos) :
    Arrow.Events.EventStream.Equivalent (readAll limits input ordinals) (.ok ⟨p.schema, p.trace⟩) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.readAll_int32_equivalent
    opened nonempty p eos

end Silmaril.Formats.Parquet.FlatProjection.Events
