module

import Silmaril.Logic.WhileInstitution.Effects.Thms

/-! # Small execution families separating effect and race observations -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Effects.Examples

open Silmaril.Logic.WhileInstitution.Effects

variable {R S : Type}

-- Each thread has one access. The optional edge orders the write before the read.
def pair (x y : R) (ordered : Bool) : Execution Bool R where
  Event := Bool
  thread := id
  kind e := if e then .read else .write
  resource e := if e then y else x
  before e d := ordered = true ∧ e = false ∧ d = true
  irrefl _ h := Bool.false_ne_true (h.2.1.symm.trans h.2.2)
  trans h g := ⟨h.1, h.2.1, g.2.2⟩

theorem pair_race (x y z : R) (ordered : Bool) :
    (pair x y ordered).Race z ↔ x = z ∧ y = z ∧ ordered = false := by
  simp [Execution.Race, Execution.Conflict, Execution.Concurrent, Kind.clashes,
    pair, Bool.exists_bool, and_comm, and_left_comm, and_assoc]

theorem pair_accesses (x z : R) (ordered : Bool) (k : Kind) :
    (pair x x ordered).Accesses k z ↔ x = z := by
  cases k <;> simp [Execution.Accesses, pair]

theorem same_kind (x : R) (k : Kind) :
    ({ pair x x false with kind := fun _ => k } : Execution Bool R).Race x ↔ k = .write := by
  simp [Execution.Race, Execution.Conflict, Execution.Concurrent, Kind.clashes,
    pair, Bool.exists_bool]

def both (_ : Bool) : Prop := True
def first (i : Bool) : Prop := i = false

-- The restriction keeps the ordered execution on resource false.
def runs (i : Bool) : Execution Bool Bool := pair i i (!i)

theorem strict_refinement : Refines first both ∧ first false ∧ both true ∧ ¬ first true :=
  ⟨fun _ _ => trivial, rfl, trivial, by simp [first]⟩

theorem strict_effects (k : Kind) :
    May runs both k true ∧ ¬ May runs first k true ∧
    Must runs first k false ∧ ¬ Must runs both k false := by
  simp [May, Must, runs, both, first, pair_accesses, Bool.forall_bool]

theorem strict_races :
    MayRace runs both true ∧ (∀ x, RaceFree runs first x) ∧
    StaticMayRace (footprint runs both) true ∧ ¬ StaticMayRace (footprint runs first) true := by
  have race : MayRace runs both true := ⟨true, trivial, (pair_race ..).mpr ⟨rfl, rfl, rfl⟩⟩
  refine ⟨race, ?_, mayRace_static (fun _ _ _ h => h) race, ?_⟩
  · simp [RaceFree, MayRace, first, runs, pair_race]
  · rintro ⟨t, _, k, _, _, _, ht, _⟩
    exact (strict_effects k).2.1 (may_iff_footprint.mpr ⟨t, ht⟩)

theorem ordered_warning :
    StaticMayRace (footprint runs first) false ∧ RaceFree runs first false :=
  ⟨⟨false, true, .write, .read, Bool.false_ne_true, Or.inl rfl,
    ⟨false, rfl, false, rfl, rfl, rfl⟩, ⟨false, rfl, true, rfl, rfl, rfl⟩⟩,
    strict_races.2.1 false⟩

-- Each index supplies only one of the two accesses.
def exclusive (i : Bool) : Execution Bool Unit where
  Event := Unit
  thread _ := i
  kind _ := if i then .read else .write
  resource _ := ()
  before _ _ := False
  irrefl _ h := h
  trans h _ := h

theorem exclusive_warning :
    StaticMayRace (footprint exclusive both) () ∧ RaceFree exclusive both () := by
  refine ⟨⟨false, true, .write, .read, Bool.false_ne_true, Or.inl rfl,
    ⟨false, trivial, (), rfl, rfl, rfl⟩, ⟨true, trivial, (), rfl, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨_, _, _, _, _, h, _⟩
  exact h rfl

/-- Every collision can turn an unordered pair on disjoint resources into a race. -/
theorem collision_race (f : R → S) {x y : R} (hne : x ≠ y) (eq : f x = f y) :
    (∀ z, ¬ (pair x y false).Race z) ∧ ((pair x y false).rename f).Race (f x) := by
  constructor
  · intro z h
    obtain ⟨hx, hy, _⟩ := (pair_race ..).mp h
    exact hne (hx.trans hy.symm)
  · exact ⟨false, true, ⟨rfl, eq.symm, Or.inl rfl⟩, Bool.false_ne_true,
      fun h => Bool.false_ne_true h.1, fun h => Bool.false_ne_true h.1⟩

def collapse (_ : Bool) : Unit := ()

theorem collision_warning :
    let F := footprint (fun _ => pair false true false) first
    (∀ x, ¬ StaticMayRace F x) ∧ StaticMayRace (F.rename collapse) () := by
  intro F
  constructor
  · rintro x ⟨_, _, _, _, hne, _, ⟨_, _, e, rfl, _, he⟩, ⟨_, _, d, rfl, _, hd⟩⟩
    cases e <;> cases d <;> simp_all [pair]
  · exact ⟨false, true, .write, .read, Bool.false_ne_true, Or.inl rfl,
      ⟨false, ⟨false, rfl, false, rfl, rfl, rfl⟩, rfl⟩,
      ⟨true, ⟨false, rfl, true, rfl, rfl, rfl⟩, rfl⟩⟩

/-- There is no common preimage across the two executions. -/
theorem collision_must (k : Kind) :
    Must (Execution.rename collapse ∘ runs) both k () ∧ ¬ ∃ x, Must runs both k x := by
  simp [Must, Execution.accesses_rename, runs, both, collapse, pair_accesses,
    Bool.forall_bool]

end Silmaril.Proofs.Logic.WhileInstitution.Effects.Examples
