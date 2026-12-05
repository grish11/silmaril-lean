module

public import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Defs
import Silmaril.Proofs.Servers.Redis.StreamArgv.ClockedGenerated

public section

namespace Silmaril.Servers.Redis.StreamArgv.ClockedGenerated

/-- The clocked generated decoder agrees exactly with `Spec` on arbitrary argv tails.
Every admitted form is decoded, and every decoded form is admitted. -/
theorem decode_iff (args : List Bytes) (cmd : Data.Stream.Generated.Command) :
    decodeArgs args = some (.ok cmd) ↔ Spec args cmd :=
  Proofs.Servers.Redis.StreamArgv.ClockedGenerated.decode_iff args cmd

/-- The top-level decoder (with XADD name check) agrees with `Spec`. -/
theorem decode_full_iff {word : Bytes} {args : List Bytes}
    {cmd : Data.Stream.Generated.Command}
    (name : foldName word = Name.xadd.token) :
    decode (word :: args) = some (.ok cmd) ↔ Spec args cmd :=
  Proofs.Servers.Redis.StreamArgv.ClockedGenerated.decode_full_iff name

end Silmaril.Servers.Redis.StreamArgv.ClockedGenerated
