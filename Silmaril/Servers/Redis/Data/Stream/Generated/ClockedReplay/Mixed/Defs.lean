module

public import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Defs
public import Silmaril.Servers.Redis.WireHistory.Defs

/-!
# Mixed standalone wire profile: clocked generated XADD + clock-free WireHistory

This module defines a mixed standalone wire replay profile that combines
clocked generated XADD (`XADD key (* | <ms>-*) [NOMKSTREAM] field value …`)
with clock-free WireHistory commands (lists, hashes, sets) on a shared store.

## Schedule-driven decoding

Each frame in the serial log is decoded according to a **schedule**: a list
of `FrameKind` values, one per expected frame. An `.xadd now` entry decodes
the frame as a generated XADD via `StreamArgv.ClockedGenerated.decode` and
pairs it with timestamp `now`. A `.legacy` entry decodes the frame as a
WireHistory command via `WireHistory.decode`.

The schedule determines which decoder handles each frame position. This is
explicit dispatch, not speculative routing — a `.legacy` entry that encounters
an XADD-shaped frame decodes it via `WireHistory.decode` (which returns
`.error .unsupportedCommand` for XADD since XADD is not in the list/hash/set
families). An `.xadd` entry that encounters a non-XADD frame fails.

## Shared store and WRONGTYPE

Both command families operate on the same `Data.Store`. Cross-family
interactions arise naturally:
- `XADD key * f v` creates a stream value at `key`
- `RPUSH key value` on the same `key` returns WRONGTYPE
- `HSET otherkey field value` creates a hash value
- `XADD otherkey * f v` on the same hash key returns WRONGTYPE

## Legacy step: functional deterministic restriction

For the executable replay, the legacy side uses `legacyStep`, which runs
`WireHistory.stepWith limits store request []` with an empty choice list,
then extracts the concrete `Reply` from the `ReplySpec`:

- For `.exact reply`: the reply is returned directly.
- For nondeterministic specs (`.permutation`, `.randomField`, `.sample`):
  extraction returns `none`, halting the replay. These commands are outside
  the deterministic restriction.

This functional restriction covers list commands, hash commands that return
exact replies (HSET, HGET, HDEL, HEXISTS, HLEN, HSETNX, HGETDEL, HINCRBY,
HSTRLEN, HMGET, HMSET, HRANDFIELD-negative, HRANDFIELD-0), and all set
commands except SPOP/SRANDMEMBER.

The relational specification (`MixedTraceResult`) uses the full
`WireHistory.observedStep` relation, so it covers nondeterministic commands
as well. The iff theorem (`wireReplay_iff`) connects the executable and
relational sides for the deterministic subset.

## Name disjointness

WireHistory dispatches on list (L\*, R\*), hash (H\*) and set (S\*) name
tokens. `StreamArgv.ClockedGenerated.decode` dispatches on the XADD name
token. These families are disjoint by name, so:
- A legacy frame decoded via `WireHistory.decode` never claims a generated
  XADD form.
- A generated XADD frame decoded via `ClockedGenerated.decode` never claims
  a list/hash/set form.

Within XADD, the `ClockedGenerated` profile claims only `*` and `<ms>-*`
ID forms. The existing `StreamArgv` decoder in WireHistory claims explicit-ID
XADD. These are disjoint by the ID-token recognizer (`idSpec?`), which
returns `some` for `*`/`<ms>-*` and `none` for explicit IDs.

## Scope exclusions

No MULTI/EXEC, no connection machine, no pipeline, no sorted sets or bitmaps
(these are in `SortedSets`, not base `WireHistory`), no trim, no explicit-ID
XADD, no general transaction refactor. The schedule is externally supplied.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

open Silmaril.Servers.Redis (Bytes Key foldName)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.WireHistory (ClientLog Slot)

/-- A schedule entry for one frame in the mixed serial log. -/
inductive FrameKind where
  /-- Decode as a generated XADD executed at timestamp `now`. -/
  | xadd (now : UInt64)
  /-- Decode as a clock-free WireHistory command (lists, hashes, sets). -/
  | legacy
  deriving DecidableEq, Repr

/-- The mixed request type: either a legacy WireHistory command or a timed
generated XADD command. The left branch is clock-free; the right branch
carries its command-time snapshot. -/
abbrev Request := Sum WireHistory.Request (UInt64 × Generated.Command)

/-- Extract a concrete `Reply` from a `Data.Hash.ReplySpec`. Returns `some`
for exact replies and `none` for nondeterministic specs (permutation, random
field, sample). -/
def extractExact : Data.Hash.ReplySpec → Option Reply
  | .exact reply => some reply
  | _ => none

/-- Concretize a `HashArgv.Response` (which carries a `ReplySpec`) into a
`Data.Response` (which carries a plain `Reply`). Returns `none` when the
reply spec is nondeterministic. -/
def concretize : HashArgv.Response → Option Response
  | .error err => some (.error err)
  | .ok spec => (extractExact spec).map .ok

/-- Functional step for a legacy WireHistory command on the deterministic
subset. Uses an empty choice list, extracts the exact reply from the spec.
Returns `none` for nondeterministic commands (HGETALL, HKEYS, HVALS,
HRANDFIELD, SPOP, SRANDMEMBER). -/
def legacyStep (limits : Limits) (store : Store) (request : WireHistory.Request) :
    Option (Response × Store) :=
  match WireHistory.stepWith limits store request [] with
  | none => none
  | some (spec, next) => (concretize spec).map (·, next)

/-! ## Mixed frame decoding -/

/-- Decode one frame from the wire bytes according to a schedule entry.

For `.xadd now`: reads one frame via `Wire.readFrame`, applies
`ClockedGenerated.decode` to the argv. If the argv is a recognized
generated XADD, executes `Generated.step now store cmd`.

For `.legacy`: reads one frame via `Wire.readFrame`, applies
`WireHistory.decode` to the argv. If recognized, executes the
`legacyStep` on the decoded request.

Returns `some (response, nextStore, remainingBytes)` on success,
`none` on any decoding or step failure. -/
def decodeStep (limits : Limits) (kind : FrameKind) (store : Store) (bytes : Bytes) :
    Option (Response × Store × Bytes) :=
  match Redis.Wire.readFrame bytes with
  | .error _ => none
  | .ok (argv, rest) =>
    match kind with
    | .xadd now =>
      match StreamArgv.ClockedGenerated.decode argv with
      | some (.ok cmd) =>
        let (reply, next) := Generated.step now store cmd
        some (reply, next, rest)
      | _ => none
    | .legacy =>
      match WireHistory.decode argv with
      | .ok request =>
        match legacyStep limits store request with
        | some (reply, next) => some (reply, next, rest)
        | none => none
      | .error _ => none

/-! ## Serial replay -/

/-- Replay a mixed serial log following the schedule. Each schedule entry
consumes one frame from the wire bytes and produces one response. The store
is threaded through the entries in order.

Returns `some (responses, finalStore, remainingBytes)` when all frames
decode and step successfully. Returns `none` when any frame fails. -/
def wireReplay (limits : Limits) (store : Store) (bytes : Bytes) :
    List FrameKind → Option (List Response × Store × Bytes)
  | [] => some ([], store, bytes)
  | kind :: rest => do
    let (reply, next, suffix) ← decodeStep limits kind store bytes
    let (replies, final, remaining) ← wireReplay limits next suffix rest
    return (reply :: replies, final, remaining)

/-! ## Relational specification -/

/-- The relational framing grammar for a mixed frame decoded as generated XADD. -/
def XaddFrame (wire : Bytes) (argv : List Bytes) (cmd : Generated.Command)
    (rest : Bytes) (bytes : Bytes) : Prop :=
  Redis.Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
  StreamArgv.ClockedGenerated.decode argv = some (.ok cmd)

/-- The relational framing grammar for a mixed frame decoded as a legacy command. -/
def LegacyFrame (wire : Bytes) (argv : List Bytes) (request : WireHistory.Request)
    (rest : Bytes) (bytes : Bytes) : Prop :=
  Redis.Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
  WireHistory.decode argv = .ok request

/-- The relational step for the mixed profile.

For a timed generated command: the step is `Generated.step now store cmd`,
which is functional.

For a legacy command: the step is `Data.AdmissibleHistory.atomic limits`,
which is the relational typed handler (covering nondeterminism). -/
def mixedAtomic (limits : Limits) (store : Store) (request : Request)
    (reply : Response) (next : Store) : Prop :=
  match request with
  | .inl legacyReq => Data.AdmissibleHistory.atomic limits store legacyReq reply next
  | .inr (now, cmd) => Generated.step now store cmd = (reply, next)

/-- A decoded mixed entry: the schedule kind, the decoded request, the
frame boundaries, and the wire suffix. -/
structure DecodedEntry where
  kind : FrameKind
  request : Request
  reply : Response
  next : Store

/-- The relational specification for a mixed serial trace.

`MixedTraceSpec` holds when the wire bytes contain exactly one frame per
schedule entry, each decoded and stepped according to the entry's kind,
with the store threaded through. -/
inductive MixedTraceSpec (limits : Limits) :
    Store → Bytes → List FrameKind → List Response → Store → Bytes → Prop where
  /-- Empty schedule: the initial store and bytes are the final ones. -/
  | nil (store : Store) (bytes : Bytes) :
      MixedTraceSpec limits store bytes [] [] store bytes
  /-- Timed XADD frame consumed, then the rest of the schedule. -/
  | xadd {store bytes rest now cmd reply next kinds replies final remaining} :
      (∃ wire argv, XaddFrame wire argv cmd rest bytes) →
      Generated.step now store cmd = (reply, next) →
      MixedTraceSpec limits next rest kinds replies final remaining →
      MixedTraceSpec limits store bytes (.xadd now :: kinds) (reply :: replies) final remaining
  /-- Legacy WireHistory frame consumed, then the rest of the schedule. -/
  | legacy {store bytes rest request reply next kinds replies final remaining} :
      (∃ wire argv, LegacyFrame wire argv request rest bytes) →
      mixedAtomic limits store (.inl request) reply next →
      MixedTraceSpec limits next rest kinds replies final remaining →
      MixedTraceSpec limits store bytes (.legacy :: kinds) (reply :: replies) final remaining

/-- End-to-end wire replay specification: `wireReplay` succeeds iff the
relational `MixedTraceSpec` holds for the executable deterministic subset
(where `legacyStep` returns `some`). -/
def WireReplaySpec (limits : Limits) (store₀ : Store) (bytes : Bytes)
    (schedule : List FrameKind) (replies : List Response) (store₁ : Store)
    (suffix : Bytes) : Prop :=
  MixedTraceSpec limits store₀ bytes schedule replies store₁ suffix

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
