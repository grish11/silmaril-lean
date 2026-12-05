module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Defs
public import Silmaril.Servers.Redis.StreamArgv.Defs

/-!
# Clock-aware standalone wire profile for XADD with generated IDs

This module defines a standalone wire profile for
`XADD key [NOMKSTREAM] (* | <ms>-*) field value …`.
It is an independently named profile that outputs `Data.Stream.Generated.Command`, which
requires pairing with an explicit command-time snapshot at scheduled execution via
`Data.Stream.Generated.timedStep`.

The profile is narrow: it admits only canonical XADD with `*` or `<ms>-*` ID tokens, plus
optional `NOMKSTREAM` before the ID token. It does not admit explicit IDs, trim options,
or other command families. For admitted forms, `Generated.timedStep` determines the
semantics.

The `*` form is **clock-sensitive**: its derived ID depends on the command-time snapshot
paired at execution. The `<ms>-*` form is clock-insensitive: its derived ID depends only
on the supplied milliseconds and the stream's retained last-generated ID, not on the
snapshot.

## Schedule cut

The profile does not equate client input order with execution order. The schedule
(occurrence identities and execution order) is externally supplied via the `SnapshotTrace`
pairing. The decode and schedule operations are separated: this module decodes only.
Scheduling and replay use the landed `ClockedReplay.replayTrace` from
`Data.Stream.Generated.ClockedReplay.Defs`.

The replay uses a predefined serial order where decoded command `i` uses timestamp `i`.
Two clients with independent commands that observe different orders are outside this
serial schedule; a tested mismatch boundary is provided in the Checks module.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.StreamArgv.ClockedGenerated

open ListArgv (Keyword ascii)

/-- Whether the token is a bare `*` for auto-generated IDs. -/
def auto? (word : Bytes) : Bool := word == [0x2a]

/-- Parse the ID spec from the token. Returns the `IDSpec` if recognized:
`some .auto` for `*`, `some (.milliseconds ms)` for `<ms>-*`, and `none` otherwise.
Explicit IDs, sentinels and other tokens are not recognized. -/
def idSpec? (token : Bytes) : Option Data.Stream.Generated.IDSpec :=
  if auto? token then some .auto
  else (StreamArgv.Generated.milliseconds? token).map .milliseconds

/-- Read the entry fields from the payload after the ID token.
Shared implementation with `StreamArgv.Generated.readEntry`. -/
def readEntry := StreamArgv.Generated.readEntry

/-- Decode the XADD arguments (after the command name) to a `Generated.Command`.

Returns `none` to indicate this profile does not claim the argv — the ID-position token is
neither `*` nor `<ms>-*`. Returns `some (.error e)` for claimed-but-malformed argv (wrong
arity, odd field/value tail, entry too large). Returns `some (.ok cmd)` for a valid
generated XADD command.

The function checks `NOMKSTREAM` case-insensitively in the modifier position. When
`NOMKSTREAM` is present, the ID-spec token is the next argument. When it is absent, the
second argument (after the key) is the ID-spec token. -/
def decodeArgs : List Bytes → Option (Except Error Data.Stream.Generated.Command)
  | key :: token :: payload =>
    if Keyword token "NOMKSTREAM" then
      match payload with
      | token' :: payload' =>
        match idSpec? token' with
        | some spec => some do
            let (field, value, more) ← readEntry payload'
            return .xadd key spec (field, value) more true
        | none => none
      | _ => none
    else
      match idSpec? token with
      | some spec => some do
          let (field, value, more) ← readEntry payload
          return .xadd key spec (field, value) more false
      | none => none
  | _ => none

/-- Top-level decoder. Returns `none` when the argv does not begin with an XADD command
name recognized by this profile. Returns `some` when the XADD name matches and the
profile claims the argv. -/
def decode (argv : List Bytes) : Option (Except Error Data.Stream.Generated.Command) :=
  match argv with
  | word :: args =>
    if foldName word = Name.xadd.token then decodeArgs args else none
  | _ => none

/-- The grammar for the clocked generated profile. This relates an XADD argv tail (after
the command name) to a `Data.Stream.Generated.Command`.

The two constructors correspond to the bare and `NOMKSTREAM`-prefixed forms. The `idSpec?`
hypothesis captures both `*` and `<ms>-*` in one predicate; the spec value determines
which. -/
inductive Spec : List Bytes → Data.Stream.Generated.Command → Prop where
  /-- Bare form: `key (* | <ms>-*) field value [field value …]` -/
  | bare {key token field value rest spec fields} :
      ¬Keyword token "NOMKSTREAM" → idSpec? token = some spec →
      StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Spec (key :: token :: field :: value :: rest)
        (.xadd key spec (field, value) fields false)
  /-- NOMKSTREAM form: `key NOMKSTREAM (* | <ms>-*) field value [field value …]` -/
  | nomkstream {key modifier token field value rest spec fields} :
      Keyword modifier "NOMKSTREAM" → idSpec? token = some spec →
      StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Spec (key :: modifier :: token :: field :: value :: rest)
        (.xadd key spec (field, value) fields true)

end Silmaril.Servers.Redis.StreamArgv.ClockedGenerated
