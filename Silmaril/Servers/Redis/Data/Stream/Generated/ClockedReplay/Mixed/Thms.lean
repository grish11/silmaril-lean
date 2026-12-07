module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)

/-- `legacyStep` success implies the full WireHistory relational step.

When the executable `legacyStep` succeeds, the `Data.AdmissibleHistory.atomic`
relation holds for the same request, reply and next store. This bridges the
deterministic functional step to the general relational specification. -/
theorem legacyStep_sound {limits : Limits} {store next : Store}
    {request : WireHistory.Request} {reply : Response}
    (h : legacyStep limits store request = some (reply, next)) :
    Data.AdmissibleHistory.atomic limits store request reply next :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.legacyStep_sound h

/-- Forward: executable `wireReplay` success implies `MixedTraceSpec`.

If `wireReplay` returns `some (replies, store₁, suffix)`, then the relational
`MixedTraceSpec` holds. The generated XADD steps carry exact functional equality;
the legacy steps carry the full `Data.AdmissibleHistory.atomic` relation. -/
theorem wireReplay_forward {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {schedule : List FrameKind} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : wireReplay limits store₀ bytes schedule = some (replies, store₁, suffix)) :
    MixedTraceSpec limits store₀ bytes schedule replies store₁ suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.wireReplay_forward h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
