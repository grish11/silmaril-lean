module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Proofs

open SSA.TypeModel (Reach)
open Silmaril.SSA.RVSDG (Dialect)
open Relation (ReflTransGen)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {a : Row V}

theorem unturn_turn (u : Result M (.control 2 :: a)) : unturn M (turn M u) = u := by
  rcases u with e | ⟨xs, s⟩
  · rfl
  · cases xs with | cons i xs =>
    obtain ⟨i⟩ := i
    have h : i = (0 : Fin 2) ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> rfl

theorem turn_unturn (u : Result M a ⊕ Carry M a) : turn M (unturn M u) = u := by
  rcases u with (e | ⟨x, s⟩) | ⟨x, s⟩ <;> rfl

variable {X Y : Type} {f : X → Set (Y ⊕ X)} {x : X} {y : Y}

theorem reach_iff : Reach f x y ↔ ∃ z, ReflTransGen (backedge f) x z ∧ Sum.inl y ∈ f z := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨_, .refl, h⟩
    | step h _ ih =>
      obtain ⟨z, path, exit⟩ := ih
      exact ⟨z, path.head h, exit⟩
  · rintro ⟨z, path, h⟩
    induction path using ReflTransGen.head_induction_on with
    | refl => exact .done h
    | head step _ ih => exact .step step ih

theorem finite_of_rank (I : X → Prop) (rank : X → Nat)
    (progress : ∀ x, I x → (f x).Nonempty)
    (decrease : ∀ x z, I x → backedge f x z → I z ∧ rank z < rank x)
    (hx : I x) : (∃ y, Reach f x y) ∧ ¬ InfiniteTrace (backedge f) x := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
    have next (z : X) (hz : backedge f x z) := ih z (decrease x z hx hz).2 (decrease x z hx hz).1
    constructor
    · obtain ⟨y | z, h⟩ := progress x hx
      · exact ⟨y, .done h⟩
      · obtain ⟨y, run⟩ := (next z h).1
        exact ⟨y, .step h run⟩
    · intro trace
      obtain ⟨z, hz, rest⟩ := trace.unfold
      exact (next z hz).2 rest

variable (step : X → Y ⊕ X)

theorem drive_add (m n : Nat) (x : X) :
    drive step (m + n) x = (drive step m x).elim Sum.inl (drive step n) := by
  induction m generalizing x with
  | zero => simp [drive]
  | succ m ih =>
    rw [Nat.succ_add, drive, drive]
    cases step x with
    | inl _ => rfl
    | inr _ => exact ih _

theorem reach_drive : Reach (fun t => {step t}) x y ↔ ∃ n, drive step n x = .inl y := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨1, by rw [drive, ← Set.mem_singleton_iff.mp h]; rfl⟩
    | step h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [drive, ← Set.mem_singleton_iff.mp h]; exact hn⟩
  · rintro ⟨n, e⟩
    induction n generalizing x with
    | zero => cases e
    | succ n ih =>
      rw [drive] at e
      cases h : step x with
      | inl a =>
        rw [h] at e
        exact .done ((Sum.inl.inj e) ▸ h.symm)
      | inr b =>
        rw [h] at e
        exact .step h.symm (ih e)

theorem drive_exact {n : Nat} (h : drive step n x = .inl y) :
    {z | Reach (fun t => {step t}) x z} = {y} := by
  ext z
  change Reach _ _ _ ↔ z = y
  rw [reach_drive]
  constructor
  · rintro ⟨m, hm⟩
    have e : drive step (m + n) x = .inl z := by rw [drive_add, hm]; rfl
    rw [Nat.add_comm, drive_add, h] at e
    exact Sum.inl.inj e.symm
  · rintro rfl
    exact ⟨n, h⟩

end Silmaril.MLIRSSA.Ordered.Loops.Proofs
