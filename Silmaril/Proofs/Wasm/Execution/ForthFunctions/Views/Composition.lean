module

public import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views.Projection

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views

open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Views Models
open Silmaril.Calculi Forth.Institution

variable {N H : Type} {X : Forth.Alphabet} {l : Linked N H} {s t : State H}
  {c : Forth.Effects.Config Core.Val N String (World H)}

private theorem prim_clean {p : String} (h : spec l.oracle l.ready.instance_ p s (.ok t)) :
    t.world.failure = none := by
  generalize eq : Forth.Effects.Reply.ok t = a at h
  cases h with
  | reject _ => cases eq
  | @invoke _ _ result _ _ => cases result <;> cases eq; rfl

private theorem runs_clean {n : Nat} (hc : c.world.failure = none)
    (h : Forth.Effects.Runs l.rules (spec l.oracle l.ready.instance_) n c (.inl (.ok t))) :
    t.world.failure = none := by
  induction n generalizing c with
  | zero => cases h
  | succ _ ih =>
    cases h with
    | halt step => cases step; exact hc
    | step step rest =>
      apply ih _ rest
      cases step with
      | primOk h => exact prim_clean (l := l) h
      | _ => exact hc

variable (m : Model X (@alphabet N H)) {ws p q p' q' : List X.Word}

theorem live_preserved (h : (s, .ok t) ∈ m.behavior live ws) : Live m.target t := by
  obtain ⟨hs, n, hr⟩ := (mem_onInputs m Live).mp h
  obtain ⟨ok, ext⟩ := runs_preserve hs.1 hr
  exact ⟨ok, hs.2.1.trans ext, runs_clean hs.2.2 hr⟩

theorem live_append (p q : List X.Word) (s : State H) (r : Answer H) :
    (s, r) ∈ m.behavior live (p ++ q) ↔
      (∃ t, (s, .ok t) ∈ m.behavior live p ∧ (t, r) ∈ m.behavior live q) ∨
      (∃ e t, (s, .error e t) ∈ m.behavior live p ∧ Forth.Effects.Reply.error e t = r) := by
  have split := (asSystem m).finite_append p q s r
  constructor
  · intro h
    obtain ⟨hs, run⟩ := (mem_onInputs m Live).mp h
    rcases split.mp run with ⟨t, hp, hq⟩ | ⟨e, t, hp, eq⟩
    · have first := (mem_onInputs m Live).mpr ⟨hs, hp⟩
      exact .inl ⟨t, first, (mem_onInputs m Live).mpr ⟨live_preserved m first, hq⟩⟩
    · exact .inr ⟨e, t, (mem_onInputs m Live).mpr ⟨hs, hp⟩, eq⟩
  · rintro (⟨t, hp, hq⟩ | ⟨e, t, hp, eq⟩)
    · obtain ⟨hs, first⟩ := (mem_onInputs m Live).mp hp
      exact (mem_onInputs m Live).mpr ⟨hs, split.mpr (.inl ⟨t, first, ((mem_onInputs m Live).mp hq).2⟩)⟩
    · obtain ⟨hs, first⟩ := (mem_onInputs m Live).mp hp
      exact (mem_onInputs m Live).mpr ⟨hs, split.mpr (.inr ⟨e, t, first, eq⟩)⟩

theorem live_le_append (hp : m.Sat live (.le p p')) (hq : m.Sat live (.le q q')) :
    m.Sat live (.le (p ++ q) (p' ++ q')) := by
  rintro ⟨st, r⟩ h
  apply (live_append m _ _ _ _).mpr
  rcases (live_append m p q st r).mp h with ⟨t, h, g⟩ | ⟨e, t, h, eq⟩
  · exact .inl ⟨t, hp h, hq g⟩
  · exact .inr ⟨e, t, hp h, eq⟩

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views
