module

public import Silmaril.Formats.JsonWire.Path.Defs

public section

namespace Silmaril.Proofs.Formats.JsonWire.Path

open Silmaril.Formats.JsonWire
open Silmaril.Formats.JsonWire.Path

variable {N : Type} {root target : Ast N} {steps : Steps}

private theorem resolveStep_eq_ok_some_iff {step : Step} :
    resolveStep root step = .ok (some target) ↔ StepReaches root step target := by
  constructor
  · intro h
    cases root with
    | scalar value => cases step <;> simp [resolveStep] at h
    | list items =>
      cases step with
      | index i => exact .index (Except.ok.inj h)
      | key name => simp [resolveStep] at h
    | map entries =>
      cases step with
      | index i => simp [resolveStep] at h
      | key name =>
        cases he : entries.toEntries.filter (fun e => e.1 == stringUnits name) with
        | nil => simp [resolveStep, he] at h
        | cons entry tail =>
          cases tail with
          | nil =>
            obtain ⟨units, child⟩ := entry
            have hc : child = target := by simpa [resolveStep, he] using h
            exact .key (hc ▸ he)
          | cons next rest => simp [resolveStep, he] at h
  · intro h
    cases h with
    | index hi => simp [resolveStep, hi]
    | key hk => simp [resolveStep, hk]

theorem resolve_eq_ok_some_iff :
    resolve root steps = .ok (some target) ↔ Reaches root steps target := by
  induction steps generalizing root with
  | nil =>
    constructor
    · intro h
      have hr : root = target := Option.some.inj (Except.ok.inj h)
      cases hr
      exact .nil _
    · intro h
      cases h
      rfl
  | cons step rest ih =>
    constructor
    · intro h
      cases he : resolveStep root step with
      | error e => simp [resolve, he] at h
      | ok result =>
        cases result with
        | none => simp [resolve, he] at h
        | some child =>
          exact .cons (resolveStep_eq_ok_some_iff.mp he) (ih.mp (by simpa [resolve, he] using h))
    · intro h
      cases h with
      | cons edge tail => simpa [resolve, resolveStep_eq_ok_some_iff.mpr edge] using ih.mpr tail

theorem get?_eq_some_iff : get? root steps = some target ↔ Reaches root steps target := by
  rw [← resolve_eq_ok_some_iff]
  cases h : resolve root steps <;> simp [get?, h]

theorem get?_singleton_key (root : Ast N) (name : String) :
    get? root [.key name] = getMember? root name := by
  cases root with
  | scalar value => rfl
  | list items => rfl
  | map entries =>
    cases h : entries.toEntries.filter (fun e => e.1 == stringUnits name) with
    | nil => simp [get?, resolve, resolveStep, getMember?, h]
    | cons entry tail =>
      cases tail <;> simp [get?, resolve, resolveStep, getMember?, h]

theorem resolve_append (root : Ast N) (initial remaining : Steps) :
    resolve root (initial ++ remaining) =
      match resolve root initial with
      | .ok (some child) => resolve child remaining
      | .ok none => .ok none
      | .error e => .error e := by
  induction initial generalizing root with
  | nil => rfl
  | cons step rest ih =>
    cases he : resolveStep root step with
    | error e => simp [resolve, he]
    | ok result => cases result <;> simp [resolve, he, ih]

theorem reaches_append_iff {initial remaining : Steps} :
    Reaches root (initial ++ remaining) target ↔
      ∃ child, Reaches root initial child ∧ Reaches child remaining target := by
  simp only [← resolve_eq_ok_some_iff, resolve_append]
  constructor
  · intro h
    cases hp : resolve root initial with
    | error e => simp [hp] at h
    | ok result =>
      cases result with
      | none => simp [hp] at h
      | some child => exact ⟨child, rfl, by simpa [hp] using h⟩
  · rintro ⟨child, hp, hs⟩
    simpa [hp] using hs

end Silmaril.Proofs.Formats.JsonWire.Path
