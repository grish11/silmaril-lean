module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Parse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Compile
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

theorem admitted (c : Silmaril.Wasm.Module) (p : Tree) (hf : Limits p) :
    recover c = some p ↔ ∃ m, Member p m ∧ RoundTrip.compileCore m = .ok c := by
  constructor
  · intro h
    obtain ⟨s, _, rfl⟩ := (exactCore ..).mp h
    obtain ⟨m, a⟩ := parsed s
    exact ⟨m, a.member, (compileTree a.member hf).compileCore⟩
  · rintro ⟨m, a, eq⟩
    have g := compileTree a hf
    rw [g.compileCore] at eq
    exact (Except.ok.inj eq) ▸ g.inverse

/-- An admitted child adds at most three frames to the current bound. -/
private theorem spanAt {n p b} {t : Trail} (s : Scoped n p) (h : ∀ i < n, t.distance i < b) :
    largestAt t p < b + 3 * depth p.layout := by
  induction p generalizing n t b with
  | exit i => exact h i s
  | op a p ih => exact ih s h
  | nest q p iq ip =>
    have e : ∀ i < n + 1, (Trail.wrapped t).distance i < b + 3 := by
      intro i hi
      cases i with
      | zero => simp [Trail.distance]
      | succ i => exact Nat.add_lt_add_right (h i (by omega)) _
    have := iq s.1 e
    have := ip s.2 h
    simp only [largestAt, Tree.layout, depth]; omega
  | bare q p iq ip =>
    have e : ∀ i < n, (Trail.bare t).distance i < b + 2 :=
      fun i hi => Nat.add_lt_add_right (h i hi) _
    have := iq s.1 e
    have := ip s.2 h
    simp only [largestAt, Tree.layout, depth]; omega

theorem span {n p} (s : Scoped n p) : largest p < 3 * (n + depth p.layout) := by
  rw [Nat.mul_add]
  exact spanAt s (by intro i hi; simp only [Trail.distance, jump]; omega)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
