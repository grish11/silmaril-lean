# Standalone clocked replay for bare-`*` `XADD`

> **Landing status (merged on `main`):**
> - **Semantic-only standalone clocked replay:**
>   [PR #7932](https://github.com/hiloopai/silmaril-lean/pull/7932)
>   (main merge commit [`79b449c6449684d5c9713b4b73f28e871daecce7`](https://github.com/hiloopai/silmaril-lean/commit/79b449c6449684d5c9713b4b73f28e871daecce7),
>   PR head `8922eb6019a121337ae18aa92bb222c660480bc7`).
> - **Standalone generated-`XADD` clocked wire profile (`wire-profile`):**
>   [PR #8008](https://github.com/hiloopai/silmaril-lean/pull/8008)
>   (main merge commit [`4f0717e5d1259afcf1c8b726eb7ab0eff02fa123`](https://github.com/hiloopai/silmaril-lean/commit/4f0717e5d1259afcf1c8b726eb7ab0eff02fa123),
>   PR head `0837dc1a422d7ab3f87cc965e2f24b0b7906bb48`).
>
> Neither tranche claims full client scheduling, `MULTI`/`EXEC` batched replay,
> raw Redis time-trace extraction, or bare-`*` admission in the broader
> `StreamArgv` / `WireHistory.Streams` / `WireExec.Streams` profiles.

This experimental profile extends the typed generated stream ID model
([PR #6791](https://github.com/hiloopai/silmaril-lean/pull/6791),
[stream-generated-ids.toml](stream-generated-ids.toml)) with an explicit
clocked-replay layer for standalone `XADD key [NOMKSTREAM] * field value ...`
and interleaved `<ms>-*` / explicit-ID stream commands against pinned Redis OSS
**8.12.0 GA** (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, [reference.json](../reference.json)).

[Evidence TOML (semantic)](stream-clocked-replay.toml) ·
[Definitions (semantic)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Defs.lean) ·
[Theorems (semantic)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Thms.lean) ·
[Proofs (semantic)](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Basic.lean) ·
[Kernel checks (semantic)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Checks.lean) ·
[Evidence TOML (wire)](stream-clocked-wire.toml) ·
[Definitions (wire)](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Defs.lean) ·
[Theorems (wire)](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Thms.lean) ·
[Proofs (wire)](../../../../Silmaril/Proofs/Servers/Redis/StreamArgv/ClockedGenerated.lean) ·
[Kernel checks (wire)](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Checks.lean) ·
[Wire axiom audit](../../../../tests/servers/redis-data/ClockedGeneratedWireAxioms.lean) ·
[Wire runtime probe](../../../../tests/servers/redis-data/probe_stream_clocked_wire.py) ·
[Generated-ID profile](stream-generated-ids.toml) ·
[Wire stream profile](wire-streams.md)

## Execution-order typed snapshot traces

All definitions live in namespace
`Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay`
([Defs.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Defs.lean)).

- **Typed snapshot trace (`SnapshotTrace`):**
  `abbrev SnapshotTrace := List (UInt64 × Generated.Command)` pairs each typed
  generated-stream command with an explicit command-time snapshot `now : UInt64`
  representing Redis's `commandTimeSnapshot()` when the handler runs. Pairing is
  structural—entry `i` supplies both the timestamp and the command for step `i`,
  eliminating length-mismatch side conditions.
- **Externally supplied execution order:**
  `SnapshotTrace.schedule` assigns structural occurrence identifiers `0, 1, …`
  (`schedule_snd : trace.schedule.map Prod.snd = trace`). The model replays a
  fixed trace in the supplied execution order; it does **not** schedule
  concurrent clients or lift deterministic trace replay to linearizability or
  reordered schedules.
- **Executable runner:**
  `replayTrace store trace` runs `Generated.run store trace.schedule`
  (`= Redis.runSchedule Generated.timedStep store trace.schedule`), and
  `replayResponses store trace` projects `(replayTrace store trace).1.map State.Op.resp`.

## Fixed-trace relational/runner equivalence

`TraceResult` gives the relational specification for a fixed `SnapshotTrace`:

```lean
def TraceResult (store₀ : Store) (trace : SnapshotTrace)
    (ops : List (State.Op (UInt64 × Generated.Command) Response))
    (store₁ : Store) : Prop :=
  State.Legal (State.Atomic.ofFun Generated.timedStep) store₀ ops store₁ ∧
  ops.map State.Op.req = trace
```

- `replayTrace_sound` proves that the executable runner `replayTrace` always
  satisfies `TraceResult`.
- `replayTrace_iff` proves exact equivalence for any fixed trace: there exists a
  legal operation list `ops` satisfying `TraceResult store₀ trace ops store₁`
  with responses `resps` **if and only if**
  `replayResponses store₀ trace = resps ∧ (replayTrace store₀ trace).2 = store₁`.
  Because `Generated.timedStep` is a total deterministic function, fixing the
  execution-order trace uniquely determines both responses and final store.

## Bare-`*` compensation and `UInt64` abstraction vs. Redis signed time

### Derivation and backward-clock compensation

For standalone bare-`*` `XADD`:

- `autoID (now : UInt64) (last : ID) : ID := if last.ms < now then ⟨now, 0⟩ else ID.succ last`
  matches `Generated.candidate now last .auto = some (autoID now last)`
  (`autoID_eq_candidate`), and `autoStep` specializes `Generated.step` to `.auto`
  (`autoStep_eq`).
- `clockContributes (now : UInt64) (last : ID) : Prop := last.ms < now` is
  decidable:
  - **Fresh clock (`last.ms < now`):** `autoID_clock` produces `⟨now, 0⟩`.
  - **Compensation (`now ≤ last.ms`):** `autoID_succ` produces `ID.succ last`,
    incrementing `last.seq` and carrying a saturated sequence
    `(ms, ID.maxComponent)` to `(ms + 1, 0)`.
- **Unconstrained input clock, advancing output IDs:** Input timestamps need not
  be monotonic—unchanged or regressed clocks are ordinary inputs handled by the
  successor rule. Output stream IDs strictly advance whenever `last ≠ ID.max`
  (`autoID_advance`) and are never `0-0` (`autoID_nonzero`). When neither
  snapshot contributes (`¬clockContributes now₁ (lastGenerated store key)` and
  `¬clockContributes now₂ (lastGenerated store key)`),
  `auto_time_insensitive_behind` proves `autoStep` produces the identical
  response and store for both `now₁` and `now₂`.

### `UInt64` overapproximation of signed `mstime_t`

In pinned Redis 8.12.0, `mstime_t` is `typedef long long mstime_t` (signed
64-bit; [`src/server.h` line 47][server-h-mstime]), where `-1` serves as a
no-expiry sentinel. The stream ID path casts `commandTimeSnapshot()`
(`mstime_t`) to `uint64_t` for the milliseconds component of a stream ID
([`src/t_stream.c` lines 349–358][t-stream-nextid]). The Lean model's `UInt64`
is therefore an **abstract overapproximation** of Redis's non-negative
`mstime_t` range: it covers every non-negative millisecond value Redis produces
for stream IDs, while also admitting unsigned values above `INT64_MAX` that a
signed `mstime_t` cannot hold. This overapproximation is documented rather than
refined because signed sentinel values never reach the stream ID path.

## Time erasure for explicit and `<ms>-*` commands

`isClockInsensitive : Generated.Command → Bool` is `true` for
`.xadd _ (.milliseconds _) _ _ _` (`<ms>-*`) and `.explicit _` (all explicit-ID
stream commands), and `false` for `.xadd _ .auto _ _ _` (bare-`*`).
`eraseTime tc := (0, tc.2)` replaces the timestamp with `0`.

- `milliseconds_time_projection` lifts `Generated.step_milliseconds_time_independent`,
  showing `<ms>-*` yields identical `Generated.step` results at any two
  timestamps `now₁`, `now₂`.
- `clockInsensitive_step` proves per-step time erasure: when
  `isClockInsensitive tc.2 = true`,
  `Generated.timedStep store tc = Generated.timedStep store (eraseTime tc)`.
- `clockInsensitive_trace` lifts per-step erasure to full traces by induction:
  when every command in `trace` satisfies `isClockInsensitive tc.2 = true`,
  erasing all timestamps via `trace.map eraseTime` preserves both
  `replayResponses` and the final store `(replayTrace store _).2`.

## Distinction from the model's expiry clock (model-level only)

The repository's key-expiry models ([Stage B1 `Data.ClockedStore`](clocked-store.md),
[Stage B2 `WireHistory.Clocked` / `WireExec.Clocked`](clocked-replay.md), and
[Stage B3 `ClockedSession`](clocked-session.md)) use `Lifetime.Millis` with a
**nondecreasing** advance constraint (`db.now.val ≤ now.val`) governing key
visibility and deadlines. By contrast, `ClockedReplay` takes an **unconstrained**
per-step `now : UInt64` that affects only stream ID derivation, not key
visibility or expiry deadlines.

This is strictly a **model-level separation**, **not** a claim about distinct
runtime clock samples or distinct clock hardware in Redis. In Redis 8.12.0, both
stream ID derivation (`streamNextID`) and lazy key expiry read
`server.cmd_time_snapshot` via `commandTimeSnapshot()`—the same cached value set
once per outer command execution by `enterExecutionUnit`. The Lean models keep
them separate because the expiry path enforces nondecreasing advances while the
stream ID path does not, and their modeled effects are independent.

## Evidence classes (strictly separated)

### 1. Lean proofs and kernel-checked witnesses

All 13 public theorems in
[`ClockedReplay/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Thms.lean)
(proved in
[`ClockedReplay/Basic.lean`](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Basic.lean))
use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry` and no `native_decide`:

- **Auto-ID derivation and compensation:**
  `autoID_eq_candidate`, `autoID_advance`, `autoID_nonzero`, `autoID_clock`,
  `autoID_succ`, `autoStep_eq`, `auto_time_insensitive_behind`.
- **Milliseconds projection and time erasure:**
  `milliseconds_time_projection`, `clockInsensitive_step`,
  `clockInsensitive_trace`.
- **Fixed-trace schedule and relational/runner equivalence:**
  `schedule_snd`, `replayTrace_sound`, `replayTrace_iff`.

Separately from those universal theorems,
[`ClockedReplay/Checks.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Checks.lean)
kernel-checks concrete `rfl` / `decide` witnesses for clock sensitivity,
backward-clock compensation, maxed-sequence carry, `clockContributes`
decidability, `autoStep` evaluation, behind-clock time insensitivity, `<ms>-*`
projection, multi-step trace replay with clock regression, `replayTrace_sound`,
and per-step/trace-level time erasure.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Checks
```

### 2. Finite runtime probes (independent of Lean)

Empirical runtime checks reuse the existing generated-ID probe from PR #6791:
[`tests/servers/redis-data/probe_stream_generated_ids.py`](../../../../tests/servers/redis-data/probe_stream_generated_ids.py)
against the pinned Redis 8.12.0 Docker image
`docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`
(recorded under `[runtime_probes]` in [stream-clocked-replay.toml](stream-clocked-replay.toml)).

- Covers five finite scenarios: `missing`, `wrong_type`, `clock`,
  `milliseconds`, and `exhausted`.
- **No wall-clock control:** Compensation (`clock` scenario) and exhaustion
  (`exhausted` scenario) are exercised deterministically by seeding far-future
  explicit IDs so `now ≤ last.ms` triggers the successor rule without
  manipulating the host clock.
- **Bounded real-clock observation:** The only real-clock check is
  `missing/mauto`, which brackets bare-`*` with `TIME` readings and asserts
  `lo ≤ ms ≤ hi` and `seq = 0`.
- These probes are independent finite checks against Redis
  (`compares_lean_output = false` in [stream-generated-ids.toml](stream-generated-ids.toml))
  and do not prove C refinement.

```sh
cd tests/servers/redis-data && python3 -B probe_stream_generated_ids.py
```

### 3. `EXEC` time-sharing source audit (source-audit only)

PR #7932 records the `EXEC` snapshot-sharing mechanism in pinned Redis 8.12.0
(`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`) as a **source-audit seam only**
(`[exec_time_sharing].implemented = false` in
[stream-clocked-replay.toml](stream-clocked-replay.toml); neither modeled in
Lean nor runtime-measured by this tranche):

- `commandTimeSnapshot()` ([`src/server.c` lines 263–277][server-c-snap])
  returns `server.cmd_time_snapshot`.
- `enterExecutionUnit` ([`src/server.c` lines 1450–1462][server-c-enter])
  guards taking a new snapshot on `server.execution_nesting` transitioning
  `0 → 1`.
- `call()` ([`src/server.c` lines 4222–4290][server-c-call]) calls
  `enterExecutionUnit(1, call_timer)` at ~line 4285 before invoking the handler.
- Inside `execCommand` ([`src/multi.c` lines 127–257][multi-c-exec]), the outer
  `call()` transitions nesting `0 → 1` (capturing one snapshot), whereas each
  inner `call(c, CMD_CALL_FULL)` for queued commands transitions `1 → 2`
  (skipping the snapshot), so all queued commands share one
  `commandTimeSnapshot()`.
- `streamNextID` ([`src/t_stream.c` lines 349–358][t-stream-nextid]) reads
  `commandTimeSnapshot()` for bare-`*` ID derivation.

## Standalone generated-`XADD` wire profile (PR #8008)

[PR #8008](https://github.com/hiloopai/silmaril-lean/pull/8008)
([`4f0717e5d1259afcf1c8b726eb7ab0eff02fa123`](https://github.com/hiloopai/silmaril-lean/commit/4f0717e5d1259afcf1c8b726eb7ab0eff02fa123),
[stream-clocked-wire.toml](stream-clocked-wire.toml)) adds an independently
named wire layer in namespace
`Silmaril.Servers.Redis.StreamArgv.ClockedGenerated`
([Defs.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Defs.lean),
[Thms.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Thms.lean),
[Proofs](../../../../Silmaril/Proofs/Servers/Redis/StreamArgv/ClockedGenerated.lean))
that connects framed wire bytes to `ClockedReplay.replayTrace`.

### Generated-`XADD`-only grammar and both byte encodings

- **Admitted forms (`Spec`, `decodeArgs`, `decode`):** only
  `XADD key [NOMKSTREAM] (* | <ms>-*) field value [field value ...]`:
  - `XADD` is matched case-insensitively (`foldName`).
  - `NOMKSTREAM` is an optional case-insensitive prefix (`Keyword`) immediately
    before the ID token.
  - `idSpec?` admits only bare `*` (`auto?`, `[0x2a]`) and canonical `<ms>-*`
    (`StreamArgv.Generated.milliseconds?`, where `<ms>` is a canonical unsigned
    64-bit decimal with no leading zeros except `0` and value `< 2^64`).
  - Entry payloads reuse `StreamArgv.Generated.readEntry`: at least one
    `field value` pair, an even number of trailing arguments, and
    `payloadSize ≤ maxEntryBytes`.
  - Non-`XADD` commands, explicit IDs, trim options, and other option orders
    are **unclaimed** (`decode` returns `none`). Claimed-but-malformed forms
    (e.g., missing/odd field-value pairs or oversized payload) return
    `some (.error e)`.
- **Both wire encodings and suffix preservation on rejected arguments:**
  `decodeFrame` composes `Wire.readFrame` (admitting both RESP2 multibulk
  arrays and inline command lines) with `decode`. For any syntactically valid
  wire frame, `decodeFrame bytes` returns `.ok (decode argv, rest)` with `rest`
  equal to the exact bytes following the consumed frame. In particular, when a
  frame is claimed by this profile but its arguments are rejected
  (`.ok (some (.error e), rest)`), the following bytes in `rest` are preserved
  intact for both RESP2 and inline encodings.

### Serial prefix replay with one explicit time per execution

- **One explicit timestamp per execution:**
  `wireReplay store bytes timestamps` calls
  `decodeLog bytes timestamps.length`, pairs decoded command `i` with
  `timestamps[i]` in predefined serial order (`timestamps.zip commands`), and
  runs `ClockedReplay.replayTrace store trace`, returning
  `some (responses, finalStore, suffix)`.
- **No silent truncation:** `decodeLog_length` proves that any successful
  `decodeLog bytes n = some (cmds, suffix)` yields `cmds.length = n`, so
  `timestamps.zip commands` always pairs every supplied timestamp with a
  decoded command.
- **Excess timestamps fail on a too-short log:** if `bytes` does not begin with
  `timestamps.length` consecutive valid claimed `XADD` frames (too few frames,
  framing error, unclaimed command, or argument error), `decodeLog` and
  `wireReplay` return `none`.
- **Fewer timestamps leave the exact suffix (prefix semantics):** if `bytes`
  contains more frames than `timestamps.length`, `wireReplay` consumes only the
  first `timestamps.length` frames and returns the exact unprocessed remaining
  bytes as `suffix`.

### Wire profile evidence classes (strictly separated)

1. **Universal relational and algebraic Lean theorems**
   ([Thms.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Thms.lean),
   proved in
   [Proofs/ClockedGenerated.lean](../../../../Silmaril/Proofs/Servers/Redis/StreamArgv/ClockedGenerated.lean),
   audited by
   [ClockedGeneratedWireAxioms.lean](../../../../tests/servers/redis-data/ClockedGeneratedWireAxioms.lean)):
   - `decode_iff` and `decode_full_iff` establish exact equivalence between
     `decodeArgs`/`decode` and `Spec`.
   - `decodeLog_iff` proves `decodeLog bytes n = some (cmds, suffix) ↔ DecodeLogSpec bytes n cmds suffix`,
     where `DecodeLogSpec` is the inductive relational specification over
     `Wire.Frame` and `decode`.
   - `decodeLog_length` proves `cmds.length = n`.
   - `wireReplay_iff` equates `wireReplay` to `decodeLog` composed with
     `ClockedReplay.replayResponses` and `ClockedReplay.replayTrace`.
   - `wireReplay_spec` gives the end-to-end relational theorem:
     `wireReplay store bytes timestamps = some (responses, store', suffix)`
     **if and only if** there exist `cmds` and `ops` such that
     `DecodeLogSpec bytes timestamps.length cmds suffix`,
     `ClockedReplay.TraceResult store (timestamps.zip cmds) ops store'`, and
     `ops.map State.Op.resp = responses`.
2. **Concrete kernel-checked Lean witnesses**
   ([Checks.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Checks.lean)):
   finite `rfl` / `decide` / `cbv` examples—separate from the universal
   theorems above—covering `idSpec?` parsing, `decodeArgs`/`decode` agreement,
   RESP2 and inline `Wire.readFrame`, clock-sensitive bare-`*` replies,
   behind-retained compensation, `NOMKSTREAM` missing/existing behavior, a
   serial order cut mismatch boundary (`[(5, cmd), (10, cmd)]` producing
   `[5-0, 10-0]` vs. `[(10, cmd), (5, cmd)]` producing `[10-0, 10-1]`),
   `<ms>-*` clock erasure, `decodeFrame` (RESP2 and inline), end-to-end
   `wireReplay` agreement across RESP2 and inline encodings, nonempty suffix
   preservation on rejected arguments, excess timestamps failing (`none`), and
   fewer timestamps returning the exact remaining suffix.
3. **Pinned Redis 8.12.0 runtime evidence (independent of Lean)**
   ([probe_stream_clocked_wire.py](../../../../tests/servers/redis-data/probe_stream_clocked_wire.py),
   recorded under `[runtime_probes]` in
   [stream-clocked-wire.toml](stream-clocked-wire.toml)):
   finite empirical checks against the pinned Redis 8.12.0 Docker image
   (`docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`)
   covering 8 scenarios (`bare_auto`, `bare_ms`, `nomkstream_missing`,
   `nomkstream_existing`, `clock_sensitivity`, `compensation`, `wrong_type`,
   and `exhaustion`). As in the semantic probe, `TIME` bracketing bounds
   real-clock bare-`*` replies while far-future explicit IDs exercise
   compensation and `ID.max` exhaustion without host-clock manipulation; this
   is independent empirical evidence and does not extract raw Redis server time
   traces or prove C refinement.

```sh
lake build --wfail +Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Checks
lake env lean --run tests/servers/redis-data/ClockedGeneratedWireAxioms.lean
cd tests/servers/redis-data && python3 -B probe_stream_clocked_wire.py
```

## Exclusions and scope boundaries

Recorded under `[excluded]` in [stream-clocked-replay.toml](stream-clocked-replay.toml)
and [stream-clocked-wire.toml](stream-clocked-wire.toml), the following remain
**outside both PR #7932 and PR #8008**:

- **Broader wire profiles and non-admitted forms:** `StreamArgv.ClockedGenerated`
  (PR #8008) is a standalone generated-`XADD`-only serial prefix profile; it
  does not admit explicit IDs, trim options, other option orders, or other
  command families, and the broader `StreamArgv`, `WireHistory.Streams`, and
  `WireExec.Streams` profiles still do not admit bare-`*` (the separately named
  generated-aware profile in [wire-streams.md](wire-streams.md) covers
  clock-free `<ms>-*` only).
- **Full client scheduling / concurrent interleaving:** replay consumes a
  predefined serial order with externally supplied timestamps; multi-client
  scheduling and reordered schedules are outside this profile (the serial order
  cut boundary is witnessed in `ClockedGenerated/Checks.lean`).
- **`EXEC` batched replay** (the nesting-guard time-sharing seam above is
  source-audited only, not implemented).
- **Raw Redis time-trace extraction:** timestamps are explicit `List UInt64`
  inputs supplied to `wireReplay` / `replayTrace`, not extracted from live
  Redis wire captures or server internals.
- **`WATCH`**, key-expiry integration, and `ClockedSession.Millis` unification.
- **Generated trimming** (bare-`*` or `<ms>-*` combined with `MAXLEN`/`MINID`).
- **`Data.Sequential` routing** of bare-`*`.
- **Redis C refinement** (unproved).

[server-h-mstime]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.h#L47
[server-c-snap]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L263-L277
[server-c-enter]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1450-L1462
[server-c-call]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4222-L4290
[multi-c-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L127-L257
[t-stream-nextid]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_stream.c#L349-L358
