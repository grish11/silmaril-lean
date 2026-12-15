module

public import Silmaril.Semantics.While.Atomic.Trace.Defs
public import Silmaril.Semantics.Brookes.While.Thms

public section

namespace Silmaril.Semantics.While.Atomic.Trace.Proofs

open Silmaril.Semantics.Brookes

variable {σ : Type*}

theorem parallel_effect_iff (f g : σ → σ → Prop) (s t : σ) :
    (Command.parallel (While.effect f) (While.effect g)).completes s t () ↔
      (∃ m, f s m ∧ g m t) ∨ (∃ m, g s m ∧ f m t) := by
  unfold While.effect Behavior.atomic
  rw [Command.parallel_generate, Behavior.completes_generate_iff]
  constructor
  · rintro ⟨_, _, ⟨_, _, _, _, ⟨a, b, rfl, hf⟩, ⟨c, d, rfl, hg⟩, sh⟩, run⟩
    grind only [cases Shuffle, cases Runs]
  · rintro (⟨m, hf, hg⟩ | ⟨m, hg, hf⟩)
    · exact ⟨[(s, m), (m, t)], by simp, ⟨[(s, m)], [(m, t)], by simp, by simp,
        ⟨s, m, rfl, hf⟩, ⟨m, t, rfl, hg⟩, .left _ (.right _ .nil)⟩, .cons (.cons (.nil t))⟩
    · exact ⟨[(s, m), (m, t)], by simp, ⟨[(m, t)], [(s, m)], by simp, by simp,
        ⟨m, t, rfl, hf⟩, ⟨s, m, rfl, hg⟩, .right _ (.left _ .nil)⟩, .cons (.cons (.nil t))⟩

variable {ι V X : Type*} [DecidableEq ι] (extra : X → Store ι V → Store ι V)

theorem parallel_atoms_iff (a b : Atom ι V X) (s t : Store ι V) :
    (denotePar extra (.par (.atom a) (.atom b))).completes s t () ↔
      t = step extra b (step extra a s) ∨ t = step extra a (step extra b s) := by
  change (Command.parallel (act extra a) (act extra b)).completes s t () ↔ _
  simp [act, parallel_effect_iff]

theorem increments_iff (x : ι) (s t : Store ι UInt8) :
    (denotePar Empty.elim (increments x)).completes s t () ↔
      t = Function.update s x (s x + 2) := by
  simp [increments, increment, parallel_atoms_iff, step, assign, value,
    Function.update_idem, UInt8.add_assoc]

private theorem split_accepts (x : ι) (s m : Store ι UInt8) :
    (splitIncrement x).accepts [(s, s), (m, Function.update m x (s x + 1))] () := by
  apply Behavior.bind_accepts_iff.mpr
  refine ⟨[(s, s)], [(m, Function.update m x (s x + 1))], s x, ?_, ?_, .refl _⟩
  · exact Behavior.atomic_completes_iff.mpr ⟨rfl, rfl⟩
  · exact While.effect_completes_iff.mpr rfl

theorem lost_update (x : ι) (s : Store ι UInt8) :
    let t := Function.update s x (s x + 1)
    (Command.parallel (splitIncrement x) (splitIncrement x)).completes s t () ∧
      ¬ (denotePar Empty.elim (increments x)).completes s t () := by
  let t := Function.update s x (s x + 1)
  constructor
  · apply Command.parallel_completes_iff.mpr
    refine ⟨[(s, s), (s, t)], [(s, s), (t, t)], [(s, s), (s, s), (s, t), (t, t)],
      split_accepts x s s, ?_, .left _ (.right _ (.left _ (.right _ .nil))),
      .cons (.cons (.cons (.cons (.nil t))))⟩
    simpa [t, Function.update_idem] using split_accepts x s t
  · intro h
    have eq := congrFun ((increments_iff x s t).mp h) x
    simp [t] at eq

end Silmaril.Semantics.While.Atomic.Trace.Proofs
