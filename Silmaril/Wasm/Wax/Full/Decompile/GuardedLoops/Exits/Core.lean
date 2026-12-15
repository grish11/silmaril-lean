module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Trail

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Slots (Cursor Op advance edge leave start)

/-- Depth in the stack of admitted void blocks. Zero selects the nearest block. -/
inductive Tree where
  | exit (index : Nat)
  | op (a : Op) (rest : Tree)
  | nest (inner rest : Tree)
  | bare (inner rest : Tree)
  deriving DecidableEq, Repr

/-- Forget branch choices for the existing slot allocator. -/
def Tree.layout : Tree → Plan
  | .exit _ => .exit
  | .op a p => .op a p.layout
  | .bare q p | .nest q p => .child q.layout p.layout

/-- Embed the original all-bare child grammar. -/
def fromPlan : Plan → Tree
  | .exit => .exit 0
  | .op a p => .op a (fromPlan p)
  | .child q p => .bare (fromPlan q) (fromPlan p)

def Scoped : Nat → Tree → Prop
  | n, .exit i => i < n
  | n, .op _ p => Scoped n p
  | n, .bare q p => Scoped n q ∧ Scoped n p
  | n, .nest q p => Scoped (n + 1) q ∧ Scoped n p

def largestAt (t : Trail) : Tree → Nat
  | .exit i => t.distance i
  | .op _ p => largestAt t p
  | .nest q p => max (largestAt (.wrapped t) q) (largestAt t p)
  | .bare q p => max (largestAt (.bare t) q) (largestAt t p)

abbrev largest := largestAt .base

def Limits (p : Tree) := 2 + count p.layout ≤ 2 ^ 32 ∧ largest p < 2 ^ 32

instance (p : Tree) : Decidable (Limits p) := inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

def enclose (a : Nat) (ts : List Target.BInstr) : Target.BInstr :=
  .block () none [wrap a ts]

def numericAt (t : Trail) (c : Cursor) : Tree → List Target.BInstr
  | .exit i => terminal c.active (t.distance i)
  | .op a p => Slots.pair (R := .binary) id (edge c a) ++ numericAt t (advance c a) p
  | .nest q p => enclose c.active (numericAt (.wrapped t) c q) :: numericAt t (leave c (finish c q.layout)) p
  | .bare q p => wrap c.active (numericAt (.bare t) c q) :: numericAt t (leave c (finish c q.layout)) p

abbrev numeric := numericAt .base

def codeOf (p : Tree) : List Target.BInstr :=
  [enclose 0 (numeric start p), .localGet 0, .localSet 1]

def payload (p : Tree) : Target.Module :=
  { target p.layout with
    code := [{ locals := List.replicate (count p.layout) .i32, body := codeOf p }] }

def instructionsAt (t : Trail) (c : Cursor) : Tree → List Wasm.Instr
  | .exit i => tailCode c.active (t.distance i)
  | .op a p => Slots.corePair (edge c a) ++ instructionsAt t (advance c a) p
  | .nest q p => .block .empty [frame c.active (instructionsAt (.wrapped t) c q)] ::
      instructionsAt t (leave c (finish c q.layout)) p
  | .bare q p => frame c.active (instructionsAt (.bare t) c q) :: instructionsAt t (leave c (finish c q.layout)) p

abbrev instructions := instructionsAt .base

def core (p : Tree) : Wasm.Module :=
  { moduleCore p.layout with
    funcs := [⟨⟨⟨0, by decide⟩⟩, List.replicate (count p.layout) RoundTrip.i32,
      [.block .empty [frame 0 (instructions start p)], .localGet (Slots.idx 0), .localSet (Slots.idx 1)]⟩] }

def recognizeAt (t : Trail) (c : Cursor) (n : Nat) : List Target.BInstr → Option Tree
  | [.localGet 1, .brIf d, .localGet a, .localGet 1, .binOp (.i32 .sub), .localSet b, .br 1] =>
      if a = c.active ∧ b = a then (t.locate n d).map Tree.exit else none
  | .localGet i :: .localSet j :: ts => do
      let m ← Slots.classify c (i, j)
      return .op m (← recognizeAt t (advance c m) n ts)
  | .block () none [.loop () none [.localGet a, .if () none inner []]] :: ts => do
      if a ≠ c.active then none else
        let q ← recognizeAt (.wrapped t) c (n + 1) inner
        return .nest q (← recognizeAt t (leave c (finish c q.layout)) n ts)
  | .loop () none [.localGet a, .if () none inner []] :: ts => do
      if a ≠ c.active then none else
        let q ← recognizeAt (.bare t) c n inner
        return .bare q (← recognizeAt t (leave c (finish c q.layout)) n ts)
  | _ => none
termination_by ts => sizeOf ts

abbrev recognize := recognizeAt .base

def recover (m : Wasm.Module) : Option Tree := do
  let t ← (Bridge.toTarget m).toOption
  let [⟨_, [.block () none [.loop () none [.localGet 0, .if () none ts []]],
    .localGet 0, .localSet 1]⟩] := t.code | none
  let p ← recognize start 1 ts
  if Limits p ∧ Bridge.moduleEq m (core p) then some p else none

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
