module

public import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Defs
import Silmaril.Servers.Redis.StringArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv.ClockedGenerated

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv
open Silmaril.Servers.Redis.StreamArgv.ClockedGenerated

theorem decode_of_spec {args : List Bytes} {cmd : Data.Stream.Generated.Command}
    (parsed : ClockedGenerated.Spec args cmd) :
    ClockedGenerated.decodeArgs args = some (.ok cmd) := by
  cases parsed with
  | bare notNomk specEq pairs within =>
    simp [ClockedGenerated.decodeArgs, notNomk, specEq, ClockedGenerated.readEntry,
      StreamArgv.Generated.readEntry,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]
  | nomkstream nomk specEq pairs within =>
    simp [ClockedGenerated.decodeArgs, nomk, specEq, ClockedGenerated.readEntry,
      StreamArgv.Generated.readEntry,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]

private theorem readEntry_ok {payload : List Bytes} {fv : Bytes × Bytes × List (Bytes × Bytes)}
    (h : ClockedGenerated.readEntry payload = .ok fv) :
    ∃ field value rest fields,
      payload = field :: value :: rest ∧
      StringArgv.Grammar.Pairs rest fields ∧
      payloadSize payload ≤ maxEntryBytes ∧
      fv = (field, value, fields) := by
  simp [ClockedGenerated.readEntry, StreamArgv.Generated.readEntry, require, bind, Except.bind] at h
  match payload, h with
  | field :: value :: rest, h =>
    cases hpairs : StringArgv.Internal.readPairs rest [] with
    | none => simp [hpairs, Option.elim] at h
    | some fields =>
      simp only [hpairs, Option.elim] at h
      by_cases hsize : payloadSize (field :: value :: rest) > maxEntryBytes
      · simp [hsize] at h
      · simp only [hsize, ↓reduceIte, Except.ok.injEq] at h
        exact ⟨field, value, rest, fields, rfl, StringArgv.pairs_iff.mp hpairs,
               Nat.le_of_not_gt hsize, h.symm⟩

theorem spec_of_decode {args : List Bytes} {cmd : Data.Stream.Generated.Command}
    (h : ClockedGenerated.decodeArgs args = some (.ok cmd)) :
    ClockedGenerated.Spec args cmd := by
  match args with
  | [] => simp [ClockedGenerated.decodeArgs] at h
  | [_] => simp [ClockedGenerated.decodeArgs] at h
  | key :: token :: payload =>
    unfold ClockedGenerated.decodeArgs at h
    by_cases hNomk : ListArgv.Keyword token "NOMKSTREAM"
    · simp only [hNomk, ↓reduceIte] at h
      match payload, h with
      | token' :: payload', h =>
        cases hSpec : ClockedGenerated.idSpec? token' with
        | none => simp [hSpec] at h
        | some spec =>
          simp only [hSpec] at h
          cases hEntry : ClockedGenerated.readEntry payload' with
          | error e => simp [hEntry] at h
          | ok fv =>
            obtain ⟨field, value, rest, fields, hpay, hpairs, hsize, hfv⟩ := readEntry_ok hEntry
            subst hpay; subst hfv
            simp [hEntry] at h
            cases h
            exact .nomkstream hNomk hSpec hpairs hsize
    · simp only [hNomk, ↓reduceIte] at h
      cases hSpec : ClockedGenerated.idSpec? token with
      | none => simp [hSpec] at h
      | some spec =>
        simp only [hSpec] at h
        cases hEntry : ClockedGenerated.readEntry payload with
        | error e => simp [hEntry] at h
        | ok fv =>
          obtain ⟨field, value, rest, fields, hpay, hpairs, hsize, hfv⟩ := readEntry_ok hEntry
          subst hpay; subst hfv
          simp [hEntry] at h
          cases h
          exact .bare hNomk hSpec hpairs hsize

theorem decode_iff (args : List Bytes) (cmd : Data.Stream.Generated.Command) :
    ClockedGenerated.decodeArgs args = some (.ok cmd) ↔ ClockedGenerated.Spec args cmd :=
  ⟨spec_of_decode, decode_of_spec⟩

theorem decode_full_iff {word : Bytes} {args : List Bytes} {cmd : Data.Stream.Generated.Command}
    (name : foldName word = Name.xadd.token) :
    ClockedGenerated.decode (word :: args) = some (.ok cmd) ↔ ClockedGenerated.Spec args cmd := by
  simp [ClockedGenerated.decode, name, decode_iff]

/-- Wire replay iff: `wireReplay` succeeds iff `decodeLog` decodes commands from the
wire bytes and `ClockedReplay.replayResponses` produces the responses from the
timestamp-command pairing.

This composes the framing (via `Wire.readFrame` inside `decodeFrame`), the decoder (via
`decode` inside `decodeFrame`), and the typed replay (`ClockedReplay.replayTrace`). -/
theorem wireReplay_iff (store : Data.Store) (bytes : Bytes) (timestamps : List UInt64)
    (responses : List Data.Response) (store' : Data.Store) (suffix : Bytes) :
    ClockedGenerated.wireReplay store bytes timestamps = some (responses, store', suffix) ↔
    ∃ commands : List Data.Stream.Generated.Command,
      ClockedGenerated.decodeLog bytes timestamps.length = some (commands, suffix) ∧
      responses = Data.Stream.Generated.ClockedReplay.replayResponses store
        (timestamps.zip commands) ∧
      store' = (Data.Stream.Generated.ClockedReplay.replayTrace store
        (timestamps.zip commands)).2 := by
  unfold ClockedGenerated.wireReplay Data.Stream.Generated.ClockedReplay.replayResponses
  constructor
  · intro h
    match hDec : ClockedGenerated.decodeLog bytes timestamps.length with
    | none => simp [hDec, bind, Option.bind] at h
    | some (commands, suffix') =>
      refine ⟨commands, ?_, ?_, ?_⟩
      · simp only [hDec, bind, Option.bind] at h; injection h with h
        congr 1; congr 1; exact (Prod.mk.inj (Prod.mk.inj h).2).2
      · simp only [hDec, bind, Option.bind] at h; injection h with h
        exact (Prod.mk.inj h).1.symm
      · simp only [hDec, bind, Option.bind] at h; injection h with h
        exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro ⟨commands, hDec, hResp, hStore⟩
    simp only [hDec, hResp, hStore, bind, Option.bind, pure]

end Silmaril.Proofs.Servers.Redis.StreamArgv.ClockedGenerated
