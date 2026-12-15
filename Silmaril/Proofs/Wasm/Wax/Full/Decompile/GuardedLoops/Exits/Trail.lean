module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Trail

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

theorem positionExact (n d i : Nat) : position n d = some i ↔ i < n ∧ d = jump i := by
  unfold position jump; dsimp only; split <;> simp_all <;> omega

theorem minimum (t : Trail) (i : Nat) : 2 ≤ t.distance i := by
  cases t with
  | base => simp [Trail.distance, jump]
  | bare => simp [Trail.distance]
  | wrapped => cases i <;> simp [Trail.distance]

theorem locateExact (t : Trail) (n d i : Nat) :
    t.locate n d = some i ↔ i < n ∧ d = t.distance i := by
  induction t generalizing n d i with
  | base => exact positionExact n d i
  | bare t ih =>
    have := minimum t i
    simp only [Trail.locate, Trail.distance, ih]; omega
  | wrapped t ih =>
    cases n with
    | zero => simp [Trail.locate]
    | succ n =>
      cases i with
      | zero => simp [Trail.locate, Trail.distance, Option.map_eq_some_iff]
      | succ i =>
        have := minimum t i
        by_cases h : d = 2
        · simp [Trail.locate, Trail.distance, h]
        · simp [Trail.locate, Trail.distance, h, Option.map_eq_some_iff, ih]; omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
