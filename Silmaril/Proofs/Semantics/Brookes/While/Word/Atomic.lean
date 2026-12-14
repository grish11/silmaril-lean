module

public import Silmaril.Semantics.Brookes.While.Defs
public import Silmaril.Semantics.Brookes.Word.Thms
public import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Semantics.Brookes.While

open Silmaril.Semantics.Brookes Silmaril.Semantics.Brookes.While

universe u v

variable {Letter : Type u} {Store : Type v} (step : Letter → Store → Store → Prop)

theorem eval_effect_accepts_iff {word : List Letter} (hne : word ≠ []) {tr : Trace Store} :
    (Word.eval (fun a => effect (step a)) word).accepts tr () ↔
      ∃ raw, List.Forall₂ (fun a (e : Transition Store) => step a e.1 e.2) word raw ∧
        Reduces raw tr := by
  induction word generalizing tr with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    by_cases empty : rest = []
    · subst rest
      rw [Word.eval_singleton, effect, Behavior.atomic_accepts_iff]
      constructor
      · rintro ⟨s, t, h, red⟩
        exact ⟨[(s, t)], .cons h .nil, red⟩
      · rintro ⟨raw, matched, red⟩
        cases matched with
        | @cons _ e _ _ h tail =>
          cases tail
          exact ⟨e.1, e.2, h, red⟩
    · rw [Word.eval, Command.seq, Behavior.bind_accepts_iff]
      constructor
      · rintro ⟨left, right, ⟨⟩, hl, hr, red⟩
        obtain ⟨s, t, h, first⟩ := Behavior.atomic_accepts_iff.mp hl
        obtain ⟨raw, matched, restRed⟩ := (ih empty).mp hr
        exact ⟨(s, t) :: raw, .cons h matched, (first.append restRed).trans red⟩
      · rintro ⟨raw, matched, red⟩
        cases matched with
        | @cons _ e _ tail h hs =>
          exact ⟨[e], tail, (), Behavior.atomic_accepts_iff.mpr ⟨e.1, e.2, h, .refl _⟩,
            (ih empty).mpr ⟨tail, hs, .refl _⟩, red⟩

theorem eval_effect_completes_iff {word : List Letter} {s t : Store} :
    (Word.eval (fun a => effect (step a)) word).completes s t () ↔
      ∃ raw, Runs s raw t ∧
        List.Forall₂ (fun a (e : Transition Store) => step a e.1 e.2) word raw := by
  by_cases empty : word = []
  · subst word
    change Word.endpoints Command.skip s t ↔ _
    rw [Word.endpoints_skip]
    constructor
    · rintro rfl
      exact ⟨[], .nil _, .nil⟩
    · rintro ⟨_, run, matched⟩
      cases matched
      cases run
      rfl
  rw [Behavior.completes, eval_effect_accepts_iff step empty]
  constructor
  · rintro ⟨raw, matched, red⟩
    exact ⟨raw, Runs.of_reduces red (.cons (.nil _)), matched⟩
  · rintro ⟨raw, run, matched⟩
    have ne : raw ≠ [] := by
      rintro rfl
      cases matched
      exact empty rfl
    exact ⟨raw, matched, run.reduces_singleton ne⟩

end Silmaril.Proofs.Semantics.Brookes.While
