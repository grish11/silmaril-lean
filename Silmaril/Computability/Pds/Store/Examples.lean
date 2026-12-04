module

public import Silmaril.Computability.Pds.Store.Thms

/-!
# The work store, run

The kernel runs the real `Turing.TM2` step function on the store machine, with the records a
**saturation round actually derives**: `Saturation.satCandidates` of a small pushdown system,
encoded with `Encode.encEdge` and pushed onto the candidate stack.

What the runs show, by computation rather than by assertion: a lookup leaves the store and the
key exactly as it found them; an append-if-absent changes the store and the **next** operation
reads the changed one — so the candidate list `[e, e]` leaves **one** record, not two; and the
table the loop ends with has exactly the members `Saturation.satStep` prescribes, while
differing from it as a *list*, which is why the simulation theorem is stated member for member.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Silmaril.Computability.Pds.Store.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## A round's own candidates -/

/-- One control root and one auxiliary state. -/
def states : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 0]

/-- Two rules at the same source and popped symbol: one with no branches, one branching back
to the source. -/
def sys : System Nat Nat := ⟨[⟨1, 0, []⟩, ⟨1, 0, [⟨1, []⟩]⟩]⟩

/-- The automaton the round starts from: no edges, the auxiliary state final. -/
def A0 : Automaton (Nat ⊕ Nat) Nat := { edges := [], final := [Sum.inr 0] }

/-- The edge the first rule derives: the vacuous obligation. -/
def e1 : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, []⟩

/-- And the second: one obligation, canonicalized against the declared states. -/
def e2 : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, [Sum.inl 1]⟩

/-- **These are the round's candidates** — not hand-written strings. -/
example : satCandidates states sys A0 = [e1, e2] := by decide

example : (encEdge e1).length = 5 := by decide

example : (encEdge e2).length = 9 := by decide

/-- Every record here is at most twelve tokens, which is the width the loop's bound takes. -/
example : (satCandidates states sys A0).all (fun x => decide ((encEdge x).length ≤ 12))
    = true := by decide

/-! ## What the machine is asked to run -/

/-- The loop's entry: the table on `str`, the candidates on `cand`, every backup stack empty. -/
def loopStart (cs es : List (Edge (Nat ⊕ Nat) Nat)) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .loop wStart (wsk [] [] (edgeStore es) [] (edgeStore cs) [])

/-- A lookup's entry: the key on `key`, the table on `str`. -/
def findStart (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    TM2.Cfg wAlph WLbl WSt :=
  wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] [] [])

/-- What we observe after `k` transitions: whether the machine has halted, the table, and what
is left of the candidates. -/
def obs (c0 : TM2.Cfg wAlph WLbl WSt) (k : Nat) :
    Option (Bool × List WSym × List WSym) :=
  (runSteps wProgram k c0).map fun c => (c.l.isNone, c.stk WStk.str, c.stk WStk.cand)

/-- And after a lookup: the label it is at, the answer, and whether the key and the table are
intact. -/
def obsFind (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) (k : Nat) :
    Option (Option WLbl × Bool × Bool × Bool) :=
  (runSteps wProgram k (findStart e es)).map fun c =>
    (c.l, c.var.hit, c.stk WStk.key == edgeKey e, c.stk WStk.str == edgeStore es)

/-! ## The lookup leaves the table alone

Twenty-five transitions to the verdict on a one-record table, with the key and the record back
where they were. -/

example : obsFind e1 [e1] 25 = some (some .ans, true, true, true) := by decide

example : obsFind e1 [] 5 = some (some .ans, false, true, true) := by decide

/-- Two records, neither of them the key (nine and four tokens): the scan reads both and
restores both. -/
example : obsFind e1 [e2, ⟨Sum.inr 0, 0, []⟩] 58 = some (some .ans, false, true, true) := by
  decide

/-- The bound is explicit, and it holds. -/
example : findBound (edgeStore [e1]).length (encEdge e1).length 1 = 53 := by decide

/-! ## The append changes the table, and the next operation reads it

The round's two candidates, inserted into an empty table: a hundred and twenty-two
transitions, and the table the machine halts with is `insertAll`'s. -/

example : obs (loopStart (satCandidates states sys A0) A0.edges) 122
    = some (true, edgeStore (insertAll (satCandidates states sys A0) A0.edges), []) := by
  decide

example : (edgeStore (insertAll (satCandidates states sys A0) A0.edges)).length = 16 := by
  decide

/-- **Duplicate suppression.** The candidate list `[e1, e1]` leaves **one** record: the second
iteration looks the record up in the table the first iteration appended it to, and finds it. -/
example : obs (loopStart [e1, e1] []) 84 = some (true, edgeStore [e1], []) := by decide

example : insertAll [e1, e1] ([] : List (Edge (Nat ⊕ Nat) Nat)) = [e1] := by decide

example : (edgeStore [e1]).length = 6 := by decide

/-- A candidate already in the table leaves it untouched, in forty-seven transitions. -/
example : obs (loopStart [e1] [e1]) 47 = some (true, edgeStore [e1], []) := by decide

/-- The loop's bound, at width twelve, one table record and two candidates. -/
example : unionBound 12 1 2 = 741 := by decide

/-! ## The table is the round's edge set

Member for member — and **not** as a list: the loop inserts the candidates in the order it pops
them, which is the reverse of `List.union`'s. That is exactly why the simulation theorem is
stated through membership, which is all `Automaton.Accepts` depends on. -/

example : (insertAll (satCandidates states sys A0) A0.edges).all
    (fun x => decide (x ∈ (satStep states sys A0).edges)) = true := by decide

example : (satStep states sys A0).edges.all
    (fun x => decide (x ∈ insertAll (satCandidates states sys A0) A0.edges)) = true := by
  decide

example : insertAll (satCandidates states sys A0) A0.edges ≠ (satStep states sys A0).edges := by
  decide

/-- The table stays duplicate-free. -/
example : (insertAll (satCandidates states sys A0) A0.edges).Nodup := by decide

/-! ## Nothing here is a unary tally

A record is a token string whose length is polynomial in the query — the store's **length** is
what a saturation grows, never the height of a counter. -/

example : (edgeStore (satCandidates states sys A0)).length = 16 := by decide

example : (edgeKey e2).length = 9 := by decide

end Silmaril.Computability.Pds.Store.Examples
