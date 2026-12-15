module

public import Silmaril.Formats.Sqlite.Vacuum.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum

theorem compactInto_roundTrip {source : Bytes} {result : Result}
    (h : compactInto source = .ok result) :
    ∃ input output, decodeSupported source = .ok input ∧
      decodeSupported result.bytes = .ok output ∧ output.observation = input.observation := by
  unfold compactInto at h
  cases hi : decodeSupported source with
  | error e => simp [bind, Except.bind, hi] at h
  | ok input =>
    cases his : input.observation with
    | error e => simp [bind, Except.bind, hi, his] at h
    | ok sourceObservation =>
      cases he : encodeSupported input with
      | error e => simp [bind, Except.bind, hi, his, he] at h
      | ok bytes =>
        cases ho : decodeSupported bytes with
        | error e => simp [bind, Except.bind, hi, his, he, ho] at h
        | ok output =>
          cases hos : output.observation with
          | error e => simp [bind, Except.bind, hi, his, he, ho, hos] at h
          | ok outputObservation =>
            by_cases eq : outputObservation = sourceObservation
            · simp [bind, Except.bind, hi, his, he, ho, hos, eq, pure, Except.pure] at h
              subst result
              exact ⟨input, output, rfl, ho, by simp [hos, his, eq]⟩
            · simp [bind, Except.bind, hi, his, he, ho, hos, eq, throw] at h

end Silmaril.Proofs.Formats.Sqlite.Vacuum
