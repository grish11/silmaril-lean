module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Core

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Slots (Cursor Op advance edge leave start)

/-- Depth in the stack of admitted void blocks. Zero selects the nearest block. -/
inductive Tree where
  | exit (index : Nat)
  | op (a : Op) (rest : Tree)
  | nest (inner rest : Tree)
  deriving DecidableEq, Repr

/-- Forget branch choices for the existing slot allocator. -/
def Tree.layout : Tree → Plan
  | .exit _ => .exit
  | .op a p => .op a p.layout
  | .nest q p => .child q.layout p.layout

def Scoped : Nat → Tree → Prop
  | n, .exit i => i < n
  | n, .op _ p => Scoped n p
  | n, .nest q p => Scoped (n + 1) q ∧ Scoped n p

/-- Each source block contributes three labels in the then arm: if, loop, block. -/
def jump (i : Nat) := 2 + 3 * i

def largest : Tree → Nat
  | .exit i => jump i
  | .op _ p => largest p
  | .nest q p => max (largest q) (largest p)

def Limits (p : Tree) := 2 + count p.layout ≤ 2 ^ 32 ∧ largest p < 2 ^ 32

instance (p : Tree) : Decidable (Limits p) := inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

def enclose (a : Nat) (ts : List Target.BInstr) : Target.BInstr :=
  .block () none [wrap a ts]

def numeric (c : Cursor) : Tree → List Target.BInstr
  | .exit i => terminal c.active (jump i)
  | .op a p => Slots.pair (R := .binary) id (edge c a) ++ numeric (advance c a) p
  | .nest q p => enclose c.active (numeric c q) :: numeric (leave c (finish c q.layout)) p

def codeOf (p : Tree) : List Target.BInstr :=
  [enclose 0 (numeric start p), .localGet 0, .localSet 1]

def payload (p : Tree) : Target.Module :=
  { target p.layout with
    code := [{ locals := List.replicate (count p.layout) .i32, body := codeOf p }] }

def instructions (c : Cursor) : Tree → List Wasm.Instr
  | .exit i => tailCode c.active (jump i)
  | .op a p => Slots.corePair (edge c a) ++ instructions (advance c a) p
  | .nest q p => .block .empty [frame c.active (instructions c q)] :: instructions (leave c (finish c q.layout)) p

def core (p : Tree) : Wasm.Module :=
  { moduleCore p.layout with
    funcs := [⟨⟨⟨0, by decide⟩⟩, List.replicate (count p.layout) RoundTrip.i32,
      [.block .empty [frame 0 (instructions start p)], .localGet (Slots.idx 0), .localSet (Slots.idx 1)]⟩] }

/-- Only source-block depths in the current environment can be inverted. -/
def position (n d : Nat) : Option Nat :=
  let i := d / 3
  if i < n ∧ jump i = d then some i else none

def recognize (c : Cursor) (n : Nat) : List Target.BInstr → Option Tree
  | [.localGet 1, .brIf d, .localGet a, .localGet 1, .binOp (.i32 .sub), .localSet b, .br 1] =>
      if a = c.active ∧ b = a then (position n d).map Tree.exit else none
  | .localGet i :: .localSet j :: ts => do
      let m ← Slots.classify c (i, j)
      return .op m (← recognize (advance c m) n ts)
  | .block () none [.loop () none [.localGet a, .if () none inner []]] :: ts => do
      if a ≠ c.active then none else
        let q ← recognize c (n + 1) inner
        return .nest q (← recognize (leave c (finish c q.layout)) n ts)
  | _ => none
termination_by ts => sizeOf ts

def recover (m : Wasm.Module) : Option Tree := do
  let t ← (Bridge.toTarget m).toOption
  let [⟨_, [.block () none [.loop () none [.localGet 0, .if () none ts []]],
    .localGet 0, .localSet 1]⟩] := t.code | none
  let p ← recognize start 1 ts
  if Limits p ∧ Bridge.moduleEq m (core p) then some p else none

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
