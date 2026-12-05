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

/-- Wire replay iff: `wireReplay` succeeds iff `decodeLog` decodes commands from the
wire bytes and `ClockedReplay.replayResponses` produces the responses from the
timestamp-command pairing. Composes framing, decoder and typed replay. -/
theorem wireReplay_iff (store : Data.Store) (bytes : Bytes) (timestamps : List UInt64)
    (responses : List Data.Response) (store' : Data.Store) (suffix : Bytes) :
    wireReplay store bytes timestamps = some (responses, store', suffix) ↔
    ∃ commands : List Data.Stream.Generated.Command,
      decodeLog bytes timestamps.length = some (commands, suffix) ∧
      responses = Data.Stream.Generated.ClockedReplay.replayResponses store
        (timestamps.zip commands) ∧
      store' = (Data.Stream.Generated.ClockedReplay.replayTrace store
        (timestamps.zip commands)).2 :=
  Proofs.Servers.Redis.StreamArgv.ClockedGenerated.wireReplay_iff store bytes timestamps
    responses store' suffix

end Silmaril.Servers.Redis.StreamArgv.ClockedGenerated
