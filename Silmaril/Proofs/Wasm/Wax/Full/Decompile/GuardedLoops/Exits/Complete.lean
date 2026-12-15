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

theorem span {n p} (s : Scoped n p) : largest p < 3 * (n + depth p.layout) := by
  induction p generalizing n with
  | exit i => simp only [Scoped] at s; simp only [largest, jump]; omega
  | op a p ih => exact ih s
  | nest q p iq ip =>
    have := iq s.1
    have := ip s.2
    simp only [largest, Tree.layout, depth]
    omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
