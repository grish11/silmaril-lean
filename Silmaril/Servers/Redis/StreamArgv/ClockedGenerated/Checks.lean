module

import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Thms
import Silmaril.Servers.Redis.Wire.Defs

/-! Kernel-checked witnesses for the clocked generated wire profile.

Each theorem is verified by `rfl`, `decide` or `cbv` — the kernel fully reduces both
sides, so there is no axiom use and no `sorry`.

Sections 1–3 inline concrete byte lists in theorem statements because `cbv` cannot
reduce private `def` byte constants (the kernel call-by-value reducer treats them as
opaque). Sections 4–8 use private defs with `rfl`, which can reduce through them.

For expressions that go through `List.splitOn` (the `<ms>-*` token parser), `cbv` in
`module` files cannot reduce through `List.brecOn`. Those goals are first simplified via
`List.splitOn_eq_splitOnP` / `List.splitOnP_cons_eq_ite_modifyHead` / `List.splitOnP_nil`
to eliminate the `brecOn`, then finished with `cbv`.

The witnesses cover:
1. IDSpec parsing: `auto?`, `idSpec?` for `*`, `<ms>-*`, and rejected tokens
2. Decoder agreement: `decodeArgs` and `decode` match concrete argv
3. Both byte encodings: RESP2 and inline frames decode to the same argv
4. Clock-sensitive reply: `timedStep` with `auto` at different times
5. Behind-retained compensation: successor rule when behind
6. NOMKSTREAM missing-key null bulk
7. Serial order cut with mismatch boundary
8. Clock erasure for ms-* subset
-/

namespace Silmaril.Servers.Redis.StreamArgv.ClockedGenerated

open Data.Stream.Generated (IDSpec)
open Data.Stream.Generated.ClockedReplay (SnapshotTrace replayResponses)

/-! ### 1. IDSpec parsing

Byte constants (inline for `cbv` compatibility):
- `[0x2a]` = `*`
- `[0x37, 0x2d, 0x2a]` = `7-*`
- `[0x30, 0x2d, 0x2a]` = `0-*`
- `[0x37]` = `7` (bare digit, not an IDSpec)
- `[0x37, 0x2d, 0x33]` = `7-3` (explicit ID, not an IDSpec)
-/

/-- `*` is auto. -/
example : idSpec? [0x2a] = some .auto := rfl

/-- Empty input returns none. -/
example : idSpec? [] = none := by
  simp only [idSpec?, auto?, StreamArgv.Generated.milliseconds?,
    List.splitOn_eq_splitOnP, List.splitOnP_nil, beq_iff_eq]
  cbv

set_option maxHeartbeats 4000000 in
/-- `<ms>-*` is milliseconds; explicit IDs and bare digits are not IDSpecs. -/
theorem idSpecParsing :
    idSpec? [0x37, 0x2d, 0x2a] = some (.milliseconds 7) ∧
    idSpec? [0x30, 0x2d, 0x2a] = some (.milliseconds 0) ∧
    idSpec? [0x37] = none ∧
    idSpec? [0x37, 0x2d, 0x33] = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [idSpec?, auto?, StreamArgv.Generated.milliseconds?,
    List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead,
    List.splitOnP_nil, List.modifyHead, beq_iff_eq] <;>
  cbv

/-! ### 2. Decoder agreement

Byte constants:
- `[0x6b]` = key `k`
- `[0x66]` = field `f`
- `[0x76]` = value `v`
- `[0x2a]` = `*`
- `[0x35, 0x2d, 0x2a]` = `5-*`
- NOMKSTREAM upper: `[0x4e, 0x4f, 0x4d, 0x4b, 0x53, 0x54, 0x52, 0x45, 0x41, 0x4d]`
- NOMKSTREAM mixed: `[0x6e, 0x4f, 0x6d, 0x4b, 0x73, 0x54, 0x72, 0x45, 0x61, 0x4d]`
- `[0x37, 0x2d, 0x33]` = `7-3` (explicit ID)
-/

set_option maxHeartbeats 8000000 in
/-- The decoder accepts bare `*`, bare `<ms>-*`, NOMKSTREAM variants, and rejects explicit
IDs. Malformed arity produces errors. -/
theorem decoderAgreement :
    -- bare *
    decodeArgs [[0x6b], [0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] .auto ([0x66], [0x76]) [] false)) ∧
    -- bare <ms>-*
    decodeArgs [[0x6b], [0x35, 0x2d, 0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] (.milliseconds 5) ([0x66], [0x76]) [] false)) ∧
    -- NOMKSTREAM *
    decodeArgs [[0x6b], [0x4e, 0x4f, 0x4d, 0x4b, 0x53, 0x54, 0x52, 0x45, 0x41, 0x4d],
        [0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] .auto ([0x66], [0x76]) [] true)) ∧
    -- NOMKSTREAM <ms>-*
    decodeArgs [[0x6b], [0x4e, 0x4f, 0x4d, 0x4b, 0x53, 0x54, 0x52, 0x45, 0x41, 0x4d],
        [0x35, 0x2d, 0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] (.milliseconds 5) ([0x66], [0x76]) [] true)) ∧
    -- Case-insensitive NOMKSTREAM
    decodeArgs [[0x6b], [0x6e, 0x4f, 0x6d, 0x4b, 0x73, 0x54, 0x72, 0x45, 0x61, 0x4d],
        [0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] .auto ([0x66], [0x76]) [] true)) ∧
    -- Explicit ID not claimed
    decodeArgs [[0x6b], [0x37, 0x2d, 0x33], [0x66], [0x76]] = none ∧
    -- Short arity
    decodeArgs [[0x6b], [0x2a]] = some (.error (.wrongArity .xadd)) ∧
    -- Odd arity
    decodeArgs [[0x6b], [0x2a], [0x66]] = some (.error (.wrongArity .xadd)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [decodeArgs, idSpec?, auto?, StreamArgv.Generated.milliseconds?,
    List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead,
    List.splitOnP_nil, List.modifyHead, beq_iff_eq] <;>
  cbv

set_option maxHeartbeats 8000000 in
/-- Top-level decoder wraps XADD name check. -/
theorem topLevelDecode :
    -- XADD (upper)
    decode [[0x58, 0x41, 0x44, 0x44], [0x6b], [0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] .auto ([0x66], [0x76]) [] false)) ∧
    -- xAdD (mixed case) with 5-*
    decode [[0x78, 0x41, 0x64, 0x44], [0x6b], [0x35, 0x2d, 0x2a], [0x66], [0x76]] =
      some (.ok (.xadd [0x6b] (.milliseconds 5) ([0x66], [0x76]) [] false)) ∧
    -- XLEN (not XADD)
    decode [[0x58, 0x4c, 0x45, 0x4e], [0x6b]] = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [decode, decodeArgs, idSpec?, auto?, StreamArgv.Generated.milliseconds?,
    List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead,
    List.splitOnP_nil, List.modifyHead, beq_iff_eq] <;>
  cbv

/-! ### 3. Both byte encodings -/

private def respFrame (argv : List Bytes) : Bytes :=
  let crlf : Bytes := [0x0d, 0x0a]
  let len (n : Nat) : Bytes :=
    if n < 10 then [0x30 + n.toUInt8] else
    let d1 := n / 10
    let d0 := n % 10
    [0x30 + d1.toUInt8, 0x30 + d0.toUInt8]
  [0x2a] ++ len argv.length ++ crlf ++
    argv.flatMap (fun arg => [0x24] ++ len arg.length ++ crlf ++ arg ++ crlf)

private def inlineFrame (argv : List Bytes) : Bytes :=
  let escaped (byte : UInt8) : Bytes :=
    if 0x20 ≤ byte && byte < 0x7f && byte != 0x22 && byte != 0x5c then [byte]
    else
      let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
      [0x5c, 0x78, hex (byte / 16), hex (byte % 16)]
  List.intercalate [0x20] (argv.map fun arg =>
    [0x22] ++ arg.flatMap escaped ++ [0x22]) ++ [0x0d, 0x0a]

private def suffix : Bytes := respFrame [[0x50, 0x49, 0x4e, 0x47]]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 8000000 in
/-- RESP2 and inline frames for `XADD key * f v` and `XADD key 5-* f v` decode correctly. -/
theorem frameDecoding (inline : Bool) :
    let xadd_ : List UInt8 := [0x58, 0x41, 0x44, 0x44]
    let key : List UInt8 := [0x6b]
    let f : List UInt8 := [0x66]
    let v : List UInt8 := [0x76]
    let autoArgv : List Bytes := [xadd_, key, [0x2a], f, v]
    let msArgv : List Bytes := [xadd_, key, [0x35, 0x2d, 0x2a], f, v]
    let fr := if inline then inlineFrame else respFrame
    Wire.readFrame (fr autoArgv ++ suffix) = .ok (autoArgv, suffix) ∧
    Wire.readFrame (fr msArgv ++ suffix) = .ok (msArgv, suffix) := by
  cases inline <;> refine ⟨?_, ?_⟩ <;> cbv

/-! ### 4. Clock-sensitive reply

Sections 4–8 use private defs; `rfl` reduces through them. -/

private def key : Key := [0x6b]
private def f : Bytes := [0x66]
private def v : Bytes := [0x76]
private def pair : Bytes × Bytes := (f, v)
private def empty : Data.Store := Data.Store.empty
private def entry (id : Data.Stream.ID) : Data.Stream.Entry := ⟨id, pair, []⟩
private def at_ (last : Data.Stream.ID) : Data.Store :=
  empty.write key (some (.stream ⟨[entry last], last⟩))

/-- Clock at 1000 on fresh key: ID is `(1000, 0)`. -/
example : (Data.Stream.Generated.timedStep empty (1000, .xadd key .auto pair)).1 =
    .ok (⟨1000, 0⟩ : Data.Stream.ID).reply := rfl

/-- Clock at 2000 on fresh key: ID is `(2000, 0)`. -/
example : (Data.Stream.Generated.timedStep empty (2000, .xadd key .auto pair)).1 =
    .ok (⟨2000, 0⟩ : Data.Stream.ID).reply := rfl

/-- The derived IDs differ: clock matters. -/
example : (⟨1000, 0⟩ : Data.Stream.ID) ≠ (⟨2000, 0⟩ : Data.Stream.ID) := by decide

/-! ### 5. Behind-retained compensation -/

/-- Clock at 3, stream at `(1000, 5)`: compensation produces `(1000, 6)`. -/
example : (Data.Stream.Generated.timedStep (at_ ⟨1000, 5⟩) (3, .xadd key .auto pair)).1 =
    .ok (⟨1000, 6⟩ : Data.Stream.ID).reply := rfl

/-- Clock at 500, same stream: same compensation result. -/
example : (Data.Stream.Generated.timedStep (at_ ⟨1000, 5⟩) (500, .xadd key .auto pair)).1 =
    .ok (⟨1000, 6⟩ : Data.Stream.ID).reply := rfl

/-- Equal clock: also successor. -/
example : (Data.Stream.Generated.timedStep (at_ ⟨1000, 5⟩) (1000, .xadd key .auto pair)).1 =
    .ok (⟨1000, 6⟩ : Data.Stream.ID).reply := rfl

/-- Advancing clock: `now > last.ms` → `(now, 0)`. -/
example : (Data.Stream.Generated.timedStep (at_ ⟨1000, 5⟩) (1001, .xadd key .auto pair)).1 =
    .ok (⟨1001, 0⟩ : Data.Stream.ID).reply := rfl

/-! ### 6. NOMKSTREAM missing-key null bulk -/

/-- NOMKSTREAM with auto on missing key: returns null and doesn't change store. -/
example : Data.Stream.Generated.timedStep empty (1000, .xadd key .auto pair [] true) =
    (.ok .null, empty) := rfl

/-- NOMKSTREAM with `<ms>-*` on missing key: returns null. -/
example : Data.Stream.Generated.timedStep empty (1000, .xadd key (.milliseconds 5) pair [] true) =
    (.ok .null, empty) := rfl

/-- NOMKSTREAM on existing key: appends normally. -/
example : (Data.Stream.Generated.timedStep (at_ ⟨1000, 5⟩) (1001, .xadd key .auto pair [] true)).1 =
    .ok (⟨1001, 0⟩ : Data.Stream.ID).reply := rfl

/-! ### 7. Serial order cut with mismatch boundary -/

private def cmd : Data.Stream.Generated.Command := .xadd key .auto pair
private def traceA : SnapshotTrace := [(5, cmd), (10, cmd)]
private def traceB : SnapshotTrace := [(10, cmd), (5, cmd)]

/-- Schedule A produces `5-0, 10-0` (second advances). -/
example : replayResponses empty traceA =
    [.ok (⟨5, 0⟩ : Data.Stream.ID).reply, .ok (⟨10, 0⟩ : Data.Stream.ID).reply] := rfl

/-- Schedule B produces `10-0, 10-1` (second behind, compensation). -/
example : replayResponses empty traceB =
    [.ok (⟨10, 0⟩ : Data.Stream.ID).reply, .ok (⟨10, 1⟩ : Data.Stream.ID).reply] := rfl

/-- The two traces produce different first IDs: `5-0` vs `10-0`. -/
example : (⟨5, 0⟩ : Data.Stream.ID) ≠ (⟨10, 0⟩ : Data.Stream.ID) := by decide

/-! ### 8. Clock erasure for ms-* subset -/

/-- `<ms>-*` command is clock-insensitive; `*` is clock-sensitive. -/
example : Data.Stream.Generated.ClockedReplay.isClockInsensitive
    (.xadd key (.milliseconds 7) pair) = true ∧
    Data.Stream.Generated.ClockedReplay.isClockInsensitive
    (.xadd key .auto pair) = false := ⟨rfl, rfl⟩

/-- A fully ms-* trace produces the same responses with erased times. -/
example :
    let trace : SnapshotTrace :=
      [(100, .xadd key (.milliseconds 8) pair), (200, .xadd key (.milliseconds 9) pair)]
    let erased := trace.map Data.Stream.Generated.ClockedReplay.eraseTime
    replayResponses empty trace = replayResponses empty erased := rfl

end Silmaril.Servers.Redis.StreamArgv.ClockedGenerated
