module

public import Silmaril.Wasm.Execution.ForthFunctions.Views.Defs
import Silmaril.Calculi.Forth.Institution.Languages.Thms

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views

open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Views Models
open Silmaril.Calculi Forth.Institution

variable {N H : Type} {X : Forth.Alphabet} (m : Model X (@alphabet N H))
  {ws : List X.Word} {φ : Sentence X} {s : State H} {r : Answer H}

theorem mem_onInputs (allowed : Linked N H → State H → Prop) :
    (s, r) ∈ m.behavior (onInputs allowed) ws ↔
      allowed m.target s ∧ (s, r) ∈ (asSystem m).behavior finite ws := by
  constructor
  · rintro ⟨_, h, good, rfl⟩
    exact ⟨good, h⟩
  · rintro ⟨good, h⟩
    exact ⟨_, h, good, rfl⟩

theorem embed_injective (l : Linked N H) : Function.Injective (embed l) :=
  fun _ _ h => congrArg (fun io : IOResult H => (io.1.stack, io.2)) h

theorem startup_image (ws : List X.Word) :
    m.behavior startup ws = embed m.target '' m.behavior (observe computed) ws := by
  rw [← operational_eq_computed]
  apply Set.ext
  rintro ⟨s, r⟩
  constructor
  · intro h
    obtain ⟨he, hr⟩ := (mem_onInputs m _).mp h
    rw [he] at hr
    exact ⟨(s.stack, r), hr, Prod.ext he.symm rfl⟩
  · rintro ⟨⟨xs, t⟩, hr, eq⟩
    cases eq
    exact (mem_onInputs m _).mpr ⟨rfl, hr⟩

theorem startup_sat_iff (φ : Sentence X) :
    m.Sat startup φ ↔ m.Sat (observe computed) φ := by
  simpa only [Silmaril.Logic.Institution.Observational.Sentence.map_id, id_eq, Model.Sat] using
    m.sat_map_iff (observe computed) id (m.behavior startup) (embed m.target)
      (embed_injective m.target) (startup_image m) φ

theorem live_implies_startup (h : m.Sat live φ) : m.Sat startup φ := by
  have sub {p q : List X.Word} (le : m.Sat live (.le p q)) : m.Sat startup (.le p q) := by
    rintro ⟨st, a⟩ hp
    obtain ⟨initial, run⟩ := (mem_onInputs m _).mp hp
    have good : Live m.target st := by
      rw [initial]
      exact ⟨m.target.valid, Core.Extend.refl m.target.valid, rfl⟩
    have hq := le ((mem_onInputs m Live).mpr ⟨good, run⟩)
    exact (mem_onInputs m _).mpr ⟨initial, ((mem_onInputs m Live).mp hq).2⟩
  cases φ with
  | le _ _ => exact sub h
  | eq _ _ => exact Set.Subset.antisymm (sub h.subset) (sub h.superset)

theorem live_iff_run :
    (s, r) ∈ m.behavior live ws ↔ Live m.target s ∧ ∃ n fuel,
      Forth.Effects.runM m.target.rules (handler m.target.oracle m.target.ready.instance_ fuel)
        n (.start (Forth.Alphabet.mapCode m.names ws) s.stack s.world) = some (.inl r) := by
  refine (mem_onInputs m Live).trans ?_
  exact and_congr_right fun hs => exec_iff hs.1

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views
