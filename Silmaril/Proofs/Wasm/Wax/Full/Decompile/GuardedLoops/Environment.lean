module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Text
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

namespace Source

open Lower

def outerScope (ll : List String) : LState :=
  { ns := ((Namespace.make.add "n").2.add "k").2, locals := [("k", "k"), ("n", "n")], labels := ll }

def emitWhile (rest : List LowerLane) (i : TypedInstr) : LowerM (List Target.TInstr) :=
  lowerAt (Control.lane :: rest) (Lower.dispatchFuel - 1) i

def emitArm (rest : List LowerLane) (i : TypedInstr) : LowerM (List Target.TInstr) :=
  lowerAt (Control.lane :: rest) (Lower.dispatchFuel - 2) i

end Source

namespace Slots

open GuardedLoops.Slots Lower Target

def space (r : Nat) : Resolve.Space := ((List.range (2 + r)).map (some ∘ name)).toArray

/-- The function-wide reservations survive a lexical scope exit. -/
def pool : Nat → Namespace
  | 0 => (Source.outerScope []).ns
  | r + 1 => ⟨(suffix (2 + r), 1) :: ("n", 2 + r) :: (pool r).existing⟩

structure Matches (c : Cursor) (s : LState) : Prop where
  valid : c.Valid
  ns : s.ns = pool c.count
  alloc : s.allocated.reverse = decls c.count
  n : s.locals.lookup "n" = some (name c.active)
  k : s.locals.lookup "k" = some "k"

def install (c : Cursor) (s : LState) : LState :=
  { s with ns := pool (c.count + 1), allocated := (some (name c.next), .i32) :: s.allocated,
           locals := ("n", name c.next) :: s.locals }

def restore (saved current : LState) : LState :=
  { current with locals := saved.locals, labels := saved.labels, retLabel := saved.retLabel }

def restored (ll : List String) (r : Nat) : Lower.LState :=
  { Source.outerScope ll with allocated := (decls r).reverse, ns := pool r }

theorem beginMatch (ll : List String) : Matches start (Source.outerScope ll) :=
  ⟨initial, rfl, rfl, by cbv, by cbv⟩

theorem installs {c s} (h : Matches c s) : Matches (advance c .bind) (install c s) := by
  refine ⟨(nextValid c h.valid .bind).1, rfl, ?_, ?_, ?_⟩
  · simp [install, advance, decls, List.range_succ, h.alloc, Cursor.next]
  · simp [install, advance]
  · simpa [install, List.lookup_cons] using h.k

theorem restores {c d s u} (h : Matches c s) (g : Matches d u) (le : c.count ≤ d.count) :
    Matches (leave c d) (restore s u) := by
  refine ⟨?_, g.ns, g.alloc, h.n, h.k⟩
  have := h.valid
  simp only [Cursor.Valid, Cursor.next, leave] at *
  omega

end Slots

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
