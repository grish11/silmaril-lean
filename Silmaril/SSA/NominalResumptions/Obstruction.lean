module

public import Mathlib.Data.Set.Countable
public import Silmaril.SSA.SegmentCoverage.Thms

/-!
# The bound does not repair the proposed base monad

**Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-monad.md` §§2–3.
See `NOTICES/KrishnaswamiSSA`. This new corollary of the one-frame
counterexample applies even to an encoding into a different carrier.
-/

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open SegmentCoverage

/-- All three sets, including the unique infinite frame sequence when covered.
For one frame, finite words are identified by their length. -/
def CountableData {X : Type} (s : OneFrame X) : Prop :=
  Set.Countable {p : ℕ × X | s.exit p.1 p.2} ∧ Set.Countable {n | s.diverge n} ∧
    Set.Countable {w : Option ℕ | w.elim s.infinite s.cover}

theorem unit_countable (s : OneFrame Unit) : CountableData s :=
  ⟨Set.to_countable _, Set.to_countable _, Set.to_countable _⟩

/-- No implementation with even left unit can cover the specified bounded
carrier faithfully and preserve the proposed return and sequencing. The
only continuation needed is constant, hence admissible even with names. -/
theorem no_bounded_base {M : Type*} (e : M) (seq : M → M → M) (read : M → OneFrame Unit)
    (unitLaw : ∀ m, seq e m = m) (returns : read e = ret ())
    (sequences : ∀ m, read (seq e m) = bind (read e) (fun _ => read m)) :
    ¬ (∀ s, Conditions s → CountableData s → ∃ m, read m = s) := by
  rintro h
  obtain ⟨m, hm⟩ := h finiteOnly finiteOnly_conditions (unit_countable _)
  exact left_unit_fails (by simpa only [unitLaw, returns, hm] using (sequences m).symm)

end Silmaril.SSA.NominalResumptions
