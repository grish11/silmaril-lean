module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops

namespace Slots

/-- Each binding introduces a new n, initialized from the current n. -/
inductive Op where
  | bind | n | k
  deriving Repr, DecidableEq

structure Cursor where
  active : Nat
  count : Nat
  deriving Repr, DecidableEq

def start : Cursor := ⟨0, 0⟩
def Cursor.next (c : Cursor) : Nat := 2 + c.count
def Cursor.Valid (c : Cursor) : Prop := c.active < c.next ∧ c.active ≠ 1

def advance (c : Cursor) : Op → Cursor
  | .bind => ⟨c.next, c.count + 1⟩
  | _ => c

/-- Restore the old lookup without returning allocated slots to the pool. -/
def leave (saved current : Cursor) : Cursor := ⟨saved.active, current.count⟩

def edge (c : Cursor) : Op → Nat × Nat
  | .bind => (c.active, c.next)
  | .n => (1, c.active)
  | .k => (c.active, 1)

def pair {R : Target.Spelling} (f : Nat → R.Idx) (ab : Nat × Nat) : List (Target.Instr R) :=
  [.localGet (f ab.1), .localSet (f ab.2)]

def classify (c : Cursor) (p : Nat × Nat) : Option Op :=
  if p = edge c .bind then some .bind
  else if p = edge c .n then some .n
  else if p = edge c .k then some .k
  else none

end Slots

open Slots (Cursor Op advance edge leave start)
open Target

/-- Every arm ends in a conditional exit and the shared subtraction step.
A child returns to the remaining statements of its parent. -/
inductive Plan where
  | exit
  | op (a : Op) (rest : Plan)
  | child (inner rest : Plan)
  deriving DecidableEq, Repr

def finish (c : Cursor) : Plan → Cursor
  | .exit => c
  | .op a p => finish (advance c a) p
  | .child q p => finish (leave c (finish c q)) p

def depth : Plan → Nat
  | .exit => 0
  | .op _ p => depth p
  | .child q p => max (depth q + 1) (depth p)

def count (p : Plan) := (finish start p).count

/-- d is the distance from the then arm to the source block e. -/
def terminal (a d : Nat) : List BInstr :=
  [.localGet 1, .brIf d, .localGet a, .localGet 1, .binOp (.i32 .sub), .localSet a, .br 1]

def wrap (a : Nat) (ts : List BInstr) : BInstr :=
  .loop () none [.localGet a, .if () none ts []]

def arm (c : Cursor) (d : Nat) : Plan → List BInstr
  | .exit => terminal c.active d
  | .op a p => Slots.pair (R := .binary) id (edge c a) ++ arm (advance c a) d p
  | .child q p => wrap c.active (arm c (d + 2) q) :: arm (leave c (finish c q)) d p

def code (p : Plan) : List BInstr :=
  [.block () none [wrap 0 (arm start 2 p)], .localGet 0, .localSet 1]

def target (p : Plan) : Target.Module :=
  { types := [#[(none, { typ := .func ⟨#[(none, .i32), (none, .i32)], #[]⟩,
                         supertype := none, final := true })]]
    functions := [0]
    code := [{ locals := List.replicate (count p) .i32, body := code p }] }

def bindings : Plan → Nat
  | .exit => 0
  | .op .bind p => bindings p + 1
  | .op _ p => bindings p
  | .child q p => bindings q + bindings p

/-- Allocation destinations in source order, including child scopes. -/
def slots (c : Cursor) : Plan → List Nat
  | .exit => []
  | .op .bind p => c.next :: slots (advance c .bind) p
  | .op _ p => slots c p
  | .child q p => slots c q ++ slots (leave c (finish c q)) p

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops
