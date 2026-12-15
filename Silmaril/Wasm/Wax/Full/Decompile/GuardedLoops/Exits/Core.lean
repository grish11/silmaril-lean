module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Trail

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Slots (Cursor Op advance edge leave start)

/-- Only the named root contributes a source target. -/
inductive Root where
  | wrapped
  | bare
  deriving DecidableEq, Repr

def Root.arity : Root → Nat
  | .wrapped => 1
  | .bare => 0

def Root.names (w : Root) (name : String) : List String :=
  match w with
  | .wrapped => [name]
  | .bare => []

/-- Terminals select the nearest or an enclosing void block by index, or just
run the shared step without a conditional exit. -/
inductive Tree where
  | exit (index : Nat)
  | op (a : Op) (rest : Tree)
  | nest (inner rest : Tree)
  | bare (inner rest : Tree)
  | step
  | before (index : Nat) (rest : Tree)
  deriving DecidableEq, Repr

/-- Keep the old terminal encoding when there are no more source statements. -/
def Tree.prependExit (i : Nat) (p : Tree) : Tree :=
  if p = .step then .exit i else .before i p

/-- Forget branch choices for the existing slot allocator. -/
def Tree.layout : Tree → Plan
  | .exit _ | .step => .exit
  | .before _ p => p.layout
  | .op a p => .op a p.layout
  | .bare q p | .nest q p => .child q.layout p.layout

/-- Embed the original all-bare child grammar. -/
def fromPlan : Plan → Tree
  | .exit => .exit 0
  | .op a p => .op a (fromPlan p)
  | .child q p => .bare (fromPlan q) (fromPlan p)

/-- Count only source blocks. The previous strict profile allows only terminal exits. -/
def ScopedWith (requireExit : Bool) : Nat → Tree → Prop
  | n, .exit i => i < n
  | n, .step => if requireExit then n = 0 else True
  | n, .before i p => if requireExit then False else i < n ∧ p ≠ .step ∧ ScopedWith requireExit n p
  | n, .op _ p => ScopedWith requireExit n p
  | n, .bare q p => ScopedWith requireExit n q ∧ ScopedWith requireExit n p
  | n, .nest q p => ScopedWith requireExit (n + 1) q ∧ ScopedWith requireExit n p

abbrev Scoped := ScopedWith false
abbrev RequiredExits := ScopedWith true

/-- The pre-existing mixed grammar has a source exit at every terminal. -/
def Tree.exitLast : Tree → Prop
  | .exit _ => True
  | .step | .before _ _ => False
  | .op _ p => p.exitLast
  | .bare q p | .nest q p => q.exitLast ∧ p.exitLast

def largestAt (t : Trail) : Tree → Nat
  | .exit i => t.distance i
  | .step => 0
  | .before i p => max (t.distance i) (largestAt t p)
  | .op _ p => largestAt t p
  | .nest q p => max (largestAt (.wrapped t) q) (largestAt t p)
  | .bare q p => max (largestAt (.bare t) q) (largestAt t p)

abbrev largest := largestAt .base

def Limits (p : Tree) := 2 + count p.layout ≤ 2 ^ 32 ∧ largest p < 2 ^ 32

instance (p : Tree) : Decidable (Limits p) := inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

def enclose (a : Nat) (ts : List Target.BInstr) : Target.BInstr :=
  .block () none [wrap a ts]

/-- The shared step and generated back edge with no conditional source exit. -/
def updateOnly (a : Nat) : List Target.BInstr :=
  [.localGet a, .localGet 1, .binOp (.i32 .sub), .localSet a, .br 1]

def coreUpdate (a : Nat) : List Wasm.Instr :=
  [.localGet (Slots.idx a), .localGet (Slots.idx 1), .intBinOp .i32 .sub,
    .localSet (Slots.idx a), .br ⟨⟨1, by decide⟩⟩]

def numericAt (t : Trail) (c : Cursor) : Tree → List Target.BInstr
  | .step => updateOnly c.active
  | .exit i => terminal c.active (t.distance i)
  | .before i p => .localGet 1 :: .brIf (t.distance i) :: numericAt t c p
  | .op a p => Slots.pair (R := .binary) id (edge c a) ++ numericAt t (advance c a) p
  | .nest q p => enclose c.active (numericAt (.wrapped t) c q) :: numericAt t (leave c (finish c q.layout)) p
  | .bare q p => wrap c.active (numericAt (.bare t) c q) :: numericAt t (leave c (finish c q.layout)) p

abbrev numeric := numericAt .base

def codeOf (p : Tree) (w : Root := .wrapped) : List Target.BInstr :=
  let ts := numeric start p
  [match w with | .wrapped => enclose 0 ts | .bare => wrap 0 ts, .localGet 0, .localSet 1]

def payload (p : Tree) (w : Root := .wrapped) : Target.Module :=
  { target p.layout with
    code := [{ locals := List.replicate (count p.layout) .i32, body := codeOf p w }] }

def instructionsAt (t : Trail) (c : Cursor) : Tree → List Wasm.Instr
  | .step => coreUpdate c.active
  | .exit i => tailCode c.active (t.distance i)
  | .before i p => .localGet (Slots.idx 1) :: .brIf (labelIdx (t.distance i)) :: instructionsAt t c p
  | .op a p => Slots.corePair (edge c a) ++ instructionsAt t (advance c a) p
  | .nest q p => .block .empty [frame c.active (instructionsAt (.wrapped t) c q)] ::
      instructionsAt t (leave c (finish c q.layout)) p
  | .bare q p => frame c.active (instructionsAt (.bare t) c q) :: instructionsAt t (leave c (finish c q.layout)) p

abbrev instructions := instructionsAt .base

def coreCode (p : Tree) (w : Root) : List Wasm.Instr :=
  let i := frame 0 (instructions start p)
  [match w with | .wrapped => .block .empty [i] | .bare => i,
    .localGet (Slots.idx 0), .localSet (Slots.idx 1)]

def core (p : Tree) (w : Root := .wrapped) : Wasm.Module :=
  { moduleCore p.layout with
    funcs := [⟨⟨⟨0, by decide⟩⟩, List.replicate (count p.layout) RoundTrip.i32,
      coreCode p w⟩] }

def recognizeAt (t : Trail) (c : Cursor) (n : Nat) : List Target.BInstr → Option Tree
  | .localGet 1 :: .brIf d :: ts => do
      let i ← t.locate n d
      return Tree.prependExit i (← recognizeAt t c n ts)
  | [.localGet a, .localGet 1, .binOp (.i32 .sub), .localSet b, .br 1] =>
      if a = c.active ∧ b = a then some .step else none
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

def outer? : List Target.BInstr → Option (Root × List Target.BInstr)
  | [.block () none [.loop () none [.localGet 0, .if () none ts []]], .localGet 0, .localSet 1] =>
      some (.wrapped, ts)
  | [.loop () none [.localGet 0, .if () none ts []], .localGet 0, .localSet 1] =>
      some (.bare, ts)
  | _ => none

/-- Read the outer frame first. Only a block around the root can seed a source target. -/
def recoverRoot (m : Wasm.Module) : Option (Root × Tree) := do
  let t ← (Bridge.toTarget m).toOption
  let [f] := t.code | none
  let (w, ts) ← outer? f.body
  let p ← recognize start w.arity ts
  if Limits p ∧ Bridge.moduleEq m (core p w) then some (w, p) else none

def readRoot (w : Root) (m : Wasm.Module) : Option Tree := do
  let (v, p) ← recoverRoot m
  if v = w then some p else none

/-- Preserve the wrapped-only entry point. -/
abbrev recover := readRoot .wrapped

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
