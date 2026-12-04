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


/-! ## Generating a round's candidates from a frozen table

The expensive half of a saturation round is reading the table. Here the machine reads a
four-record table once and emits the candidates a one-target, one-letter rule proposes —
nondeterministically **two** of them, because two stored edges read the same letter from the same
state with different obligations — while the records that do not match are passed over and the
table is put back exactly. -/

/-- Three declared states, one control root. -/
def gstates : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 0, Sum.inr 1]

/-- The same source and letter, different obligations: the two choices a lead set has. -/
def eA : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, [Sum.inr 0]⟩

def eB : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, [Sum.inr 1]⟩

/-- A different source — passed over. -/
def eC : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inr 0, 0, []⟩

/-- The same source, a different letter — also passed over. -/
def eD : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 1, [Sum.inr 0]⟩

/-- The table the round starts from. -/
def gA0 : Automaton (Nat ⊕ Nat) Nat := { edges := [eA, eB, eC, eD], final := [Sum.inr 0] }

/-- A rule with one target whose replacement word is one letter: `⟨2, 3⟩ ↪ ⟨1, [0]⟩`. -/
def grule : Rule Nat Nat := ⟨2, 3, [⟨1, [0]⟩]⟩

/-- The head the scan matches, and the head it writes. -/
def gk : List Tok := edgeHead (Sum.inl 1) 0

def gp : List Tok := edgeHead (Sum.inl 2) 3

/-- **What the machine generates is the round's candidate list.** Computed, not asserted. -/
example : genEdges (Sum.inl 1) 0 2 3 gA0.edges = satCandidates gstates ⟨[grule]⟩ gA0 := by decide

example : satCandidates gstates ⟨[grule]⟩ gA0
    = [⟨Sum.inl 2, 3, [Sum.inr 0]⟩, ⟨Sum.inl 2, 3, [Sum.inr 1]⟩] := by decide

/-- The stored obligation lists are canonical, which is the hypothesis `Thms.round_edges`
needs — and what the validator decides. -/
example : gA0.edges.all (fun e => decide (e.targets = Saturation.canon gstates e.targets))
    = true := by decide

/-- Every record here is at most twelve tokens, and so are the two heads. -/
example : (gA0.edges.map (fun e => (encEdge e).length), gk.length, gp.length)
    = ([8, 9, 4, 9], 4, 8) := by decide

/-! ### The generation step

A hundred and fifty-four transitions: four records read, two matched and reheaded, the table
back where it was. -/

/-- The scan's entry: the head on the key, the frozen table on the store, the new head on its
own stack. -/
def genEntry (kk pp : List Tok) (es : List (Edge (Nat ⊕ Nat) Nat)) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .gcmp wStart (wska (keySyms kk) [] (edgeStore es) [] [] [] [] [] (keySyms pp).reverse [])

/-- What we observe: the label, the generated records, the table, and the head. -/
def gobs (c0 : TM2.Cfg wAlph WLbl WSt) (kk : List Tok) (es : List (Edge (Nat ⊕ Nat) Nat))
    (n : Nat) : Option (Option WLbl × List WSym × Bool × Bool) :=
  (runSteps wProgram n c0).map fun c =>
    (c.l, c.stk WStk.out, c.stk WStk.str == edgeStore es, c.stk WStk.key == keySyms kk)

example : gobs (genEntry gk gp gA0.edges) gk gA0.edges 154
    = some (some .gmv, edgeStore (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse, true, true) := by
  decide

/-- The generated records are the two candidates, nineteen and eight symbols' worth. -/
example : (edgeStore (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse).length = 27 := by decide

/-- **The dead case**: a head no record carries. Ninety-seven transitions, nothing generated,
the table intact. -/
example : gobs (genEntry (edgeHead (Sum.inl 9) 0) gp gA0.edges) (edgeHead (Sum.inl 9) 0)
      gA0.edges 97 = some (some .gmv, [], true, true) := by decide

example : genEdges (Sum.inl 9) 0 2 3 gA0.edges = [] := by decide

/-- **The empty table**: five transitions, and the scan is over. -/
example : gobs (genEntry gk gp []) gk [] 5 = some (some .gmv, [], true, true) := by decide

/-- The bound is explicit, and it holds with room. -/
example : genBound 12 gk.length gp.length gA0.edges.length = 381 := by decide

/-! ### The whole round

Generation, the handover, and the candidate loop: the table the machine halts with is the old
table with the round's candidates inserted. -/

/-- What we observe at a halt: the table. -/
def robs (c0 : TM2.Cfg wAlph WLbl WSt) (n : Nat) : Option (Bool × List WSym) :=
  (runSteps wProgram n c0).map fun c => (c.l.isNone, c.stk WStk.str)

example : robs (genEntry gk gp gA0.edges) 709
    = some (true, edgeStore (insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse
      gA0.edges)) := by decide

/-- Six records: the four it started with and the two it derived. -/
example : (insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse gA0.edges).length = 6 := by
  decide

/-- **And that table is the round's**, member for member. -/
example : (insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse gA0.edges).all
    (fun x => decide (x ∈ (Saturation.satStep gstates ⟨[grule]⟩ gA0).edges)) = true := by decide

example : (Saturation.satStep gstates ⟨[grule]⟩ gA0).edges.all
    (fun x => decide (x ∈ insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse gA0.edges))
    = true := by decide

/-- **Duplicate suppression after generation**: a table that already contains the candidate the
round derives from it grows by nothing. -/
example : robs (genEntry gk gp [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩]) 264
    = some (true, edgeStore [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩]) := by decide

example : insertAll (genEdges (Sum.inl 1) 0 2 3 [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩]).reverse
      [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩] = [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩] := by decide

/-- **The dead round**: nothing generated, nothing inserted. -/
example : robs (genEntry (edgeHead (Sum.inl 9) 0) gp gA0.edges) 123
    = some (true, edgeStore gA0.edges) := by decide

/-- And the empty round. -/
example : robs (genEntry gk gp []) 23 = some (true, []) := by decide

example : roundBound 12 gk.length gp.length gA0.edges.length = 5880 := by decide


/-! ## The canonical join of two stores of alternatives

The step a rule's targets and a suffix layer are both folded with. Three declarations, so an
alternative is a three-bit mask; the union is the bitwise or; and `insert` deduplicates the
results, which is what keeps a fold's accumulator inside `2 ^ 3`. -/

/-- Three declarations: one control root and two auxiliary states. -/
def jstates : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 0, Sum.inr 1]

def S0 : List (Nat ⊕ Nat) := [Sum.inr 0]

def S1 : List (Nat ⊕ Nat) := [Sum.inr 1]

def S01 : List (Nat ⊕ Nat) := [Sum.inr 0, Sum.inr 1]

/-- A mask has one bit per declaration, duplicates included. -/
example : maskFor jstates S0 = [false, true, false] := by decide

example : maskFor jstates S01 = [false, true, true] := by decide

/-- And the or of two masks is the mask of the union. -/
example : orMask (maskFor jstates S0) (maskFor jstates S1) = maskFor jstates S01 := by decide

example : maskOf jstates (maskFor jstates S01) = Saturation.canon jstates S01 := by decide

/-- The join's entry: the two stores of alternatives, an empty accumulator, nothing else. -/
def jentry (as bs : List (List (Nat ⊕ Nat))) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .jo1 wStart (wska [] [] [] [] [] []
    (storeSyms ((as.map (maskFor jstates)).map maskToks)) []
    (storeSyms ((bs.map (maskFor jstates)).map maskToks)) [])

/-- What we observe at a halt: the accumulator, and whether **every** other stack came back
empty — the frame the next operation needs. -/
def jobs (c0 : TM2.Cfg wAlph WLbl WSt) (n : Nat) : Option (Bool × List WSym × Bool) :=
  (runSteps wProgram n c0).map fun c =>
    (c.l.isNone, c.stk WStk.str,
      c.stk WStk.cand == [] && c.stk WStk.out == [] && c.stk WStk.npre == []
        && c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.obk == []
        && c.stk WStk.pbk == [] && c.stk WStk.sbk == [] && c.stk WStk.cbk == [])

/-- What the machine should leave: the pairs, deduplicated. -/
def jresult (as bs : List (List (Nat ⊕ Nat))) : List (List Tok) :=
  insertAllRec
    ((joinPairs (as.map (maskFor jstates)) (bs.map (maskFor jstates))).reverse.map maskToks) []

/-! ### Overlapping and disjoint alternatives -/

/-- `{r₀, r₁} ∪ {r₀}` — the overlap is absorbed. Seventy transitions, one record. -/
example : jobs (jentry [S01] [S0]) 70 = some (true, storeSyms (jresult [S01] [S0]), true) := by
  decide

example : Obligation.joinStep jstates [S01] [S0] = [S01] := by decide

/-- `{r₀} ∪ {r₁}`, disjoint: the same union, the same count. -/
example : jobs (jentry [S0] [S1]) 70 = some (true, storeSyms (jresult [S0] [S1]), true) := by
  decide

example : Obligation.joinStep jstates [S0] [S1] = [S01] := by decide

/-! ### Duplicate outputs

Two **different** pairs with the same union: the second insert finds the record the first one
appended, and the accumulator keeps one. -/

example : Obligation.joinStep jstates [S0, S01] [S1] = [S01] := by decide

example : jobs (jentry [S0, S01] [S1]) 134
    = some (true, storeSyms (jresult [S0, S01] [S1]), true) := by decide

/-- One record, four symbols: three bits and a separator. -/
example : (storeSyms (jresult [S0, S01] [S1])).length = 4 := by decide

example : (jresult [S0, S01] [S1]).length = 1 := by decide

/-! ### No alternatives, and the one empty alternative

An empty store of alternatives gives **no** pairs; a store holding the single empty obligation
set gives the other store back — which is what `Obligation.joinStart` is for. -/

example : Obligation.joinStep jstates [S0] [] = [] := by decide

example : jobs (jentry [S0] []) 19 = some (true, [], true) := by decide

example : Obligation.joinStep jstates [S0, S1] [[]] = [S0, S1] := by decide

example : jobs (jentry [S0, S1] [[]]) 147
    = some (true, storeSyms (jresult [S0, S1] [[]]), true) := by decide

example : (jresult [S0, S1] [[]]).length = 2 := by decide

/-- And with no alternatives on the first store either: nine transitions. -/
example : jobs (jentry [] [S0]) 9 = some (true, [], true) := by decide

/-! ### The bounds, and the cap

The join's bound is a polynomial in the two stores' sizes and the declaration count; the
accumulator's **cap** is `2 ^ 3`, however many pairs were enumerated. -/

example : joinBound 3 2 1 = 98 := by decide

example : joinStepBound 3 2 1 0 = 284 := by decide

example : (jresult [S0, S01] [S1]).length ≤ 2 ^ jstates.length := by decide

/-- The result's records are masks, which is the hypothesis the cap needs. -/
example : (jresult [S0, S01] [S1]).all
    (fun r => decide (∃ T ∈ [S0, S1, S01], r = maskToks (maskFor jstates T))) = true := by
  decide

/-! ## The whole fold, as one machine loop

`Obligation.joinAll`, run by the machine itself: the option stores ride on the candidate stack
as a framed sequence, the loop head takes them one at a time, and each binary step's
**deduplicated** output is the next step's accumulator. The fold starts from the singleton zero
mask — the one empty obligation set — and halts when the sequence is actually spent.

The option stores are **supplied** here. Computing them is the obligation DP's job. -/

/-- The fold's entry: the singleton zero mask on the store stack, the framed sequence of option
stores on the candidate stack, nothing else. -/
def fentry (states : List (Nat ⊕ Nat)) (opts : List (List (List (Nat ⊕ Nat))))
    : TM2.Cfg wAlph WLbl WSt :=
  wcfg .over wStart (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
    (seqSyms (opts.map (fun o => (o.map (maskFor states)).map maskToks))) [] [] [] [] [])

/-- What the fold should leave on the store stack. -/
def fresult (states : List (Nat ⊕ Nat)) (opts : List (List (List (Nat ⊕ Nat))))
    : List (List Tok) :=
  (foldMasks (opts.map (fun o => o.map (maskFor states))) [maskFor states []]).map maskToks

/-- And what it denotes: one canonical obligation set per surviving mask. -/
def fsets (states : List (Nat ⊕ Nat)) (opts : List (List (List (Nat ⊕ Nat))))
    : List (List (Nat ⊕ Nat)) :=
  (foldMasks (opts.map (fun o => o.map (maskFor states))) [maskFor states []]).map
    (maskOf states)

/-! ### Three stores, overlapping alternatives and duplicates

The first store repeats an alternative, the second and third overlap with it, and the third
holds the empty obligation set as one of its choices. A thousand and sixty-five transitions,
three surviving alternatives — not the twelve pairs the three steps enumerate. -/

def fopts3 : List (List (List (Nat ⊕ Nat))) := [[S0, S1, S0], [S0, []], [[], S1]]

example : jobs (fentry jstates fopts3) 1065
    = some (true, storeSyms (fresult jstates fopts3), true) := by decide

/-- Member for member — in fact record for record — what `Obligation.joinAll` prescribes. -/
example : fsets jstates fopts3
    = Obligation.joinAll jstates id fopts3 (Obligation.joinStart jstates) := by decide

example : fsets jstates fopts3 = [S1, S0, S01] := by decide

/-- The duplicates are gone, and the cap holds — at the end and at every step. -/
example : (fresult jstates fopts3).length = 3 := by decide

example : (fresult jstates fopts3).length ≤ 2 ^ jstates.length := by decide

/-- Peak serialized work: three records of four symbols, against the capped
`2 ^ 3 * (3 + 1)`. -/
example : (storeSyms (fresult jstates fopts3)).length = 12 := by decide

example : (storeSyms (fresult jstates fopts3)).length
    ≤ 2 ^ jstates.length * (jstates.length + 1) := by decide

/-- The bound is a polynomial in the declaration count, the per-store alternative count and the
number of stores — `26395` against `1065` actual. -/
example : joinAllBound jstates.length 2 3 = 26395 := by decide

/-! ### A zero-operand fold

No stores at all: the loop head finds the sequence spent on its first look and halts in **one**
transition, with the singleton zero mask it started from — which is `Obligation.joinStart`, not
"no choices". -/

example : jobs (fentry jstates []) 1
    = some (true, storeSyms [maskToks (maskFor jstates [])], true) := by decide

example : fsets jstates [] = Obligation.joinStart jstates := by decide

example : Obligation.joinAll jstates id [] (Obligation.joinStart jstates)
    = Obligation.joinStart jstates := by decide

/-! ### Empty choices mid-fold

A store with **no** alternatives is one separator in the sequence: the step it drives enumerates
no pairs, so the accumulator becomes empty and every later step has nothing to join. The machine
still reads the rest of the sequence and halts on its actual end. -/

example : jobs (fentry jstates [[S0], [], [S1]]) 146 = some (true, [], true) := by decide

example : fsets jstates [[S0], [], [S1]] = [] := by decide

example : Obligation.joinAll jstates id [[S0], [], [S1]] (Obligation.joinStart jstates) = []
  := by decide

/-! ### Duplicate declarations

A declaration list with a repeated state gives a mask with a bit per **position**, so the mask
interface is unchanged: the fold's result denotes exactly `canon`'s own list, duplicates
included. -/

def dstates : List (Nat ⊕ Nat) := [Sum.inr 0, Sum.inr 0, Sum.inl 1]

example : maskFor dstates S0 = [true, true, false] := by decide

example : jobs (fentry dstates [[S0, S1], [S0]]) 330
    = some (true, storeSyms (fresult dstates [[S0, S1], [S0]]), true) := by decide

example : fsets dstates [[S0, S1], [S0]]
    = Obligation.joinAll dstates id [[S0, S1], [S0]] (Obligation.joinStart dstates) := by decide

example : fsets dstates [[S0, S1], [S0]] = [[Sum.inr 0, Sum.inr 0]] := by decide

end Silmaril.Computability.Pds.Store.Examples
