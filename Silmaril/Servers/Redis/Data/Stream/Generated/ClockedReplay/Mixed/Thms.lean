module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)

/-- If `WireHistory.decode` succeeds on an argv, then `ClockedGenerated.decode`
returns `none`.

Proof: a successful `WireHistory.decode` requires the command name to be a
list/hash/set token, which is not the XADD token (`dispatch?
(Name.xadd.token) = none` by `decide`). -/
theorem decode_disjoint {argv : List Bytes}
    {request : WireHistory.Request}
    (h : WireHistory.decode argv = .ok request) :
    StreamArgv.ClockedGenerated.decode argv = none :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.decode_disjoint h

/-- `legacyStep` is total on list requests and returns the same result as
`Data.Lists.step`. -/
theorem legacyStep_list (limits : Limits) (store : Store)
    (request : Data.Lists.Request) :
    legacyStep limits store (WireHistory.ofList request) =
      some (Data.Lists.step limits store request) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.legacyStep_list limits store request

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
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
    MixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.wireReplay_forward h

/-- Backward: `ListMixedTraceSpec` implies executable `wireReplay` succeeds.

Combined with `wireReplay_forward`, this gives the iff for the list command
subset: `wireReplay` succeeds iff `ListMixedTraceSpec` holds (via the forward
relation embedding `ListMixedTraceSpec` into `MixedTraceSpec`).

The list subset is deterministic because `Data.Lists.step` returns
`Response × Store` directly (always wrapped in `exactReply` by `stepWith_ofList`),
so `legacyStep` is total on list requests. -/
theorem wireReplay_list_complete {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (spec : ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix) :
    wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.wireReplay_list_complete spec

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
