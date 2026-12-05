module

public import Silmaril.Computability.Pds.Raw.Defs
public import Silmaril.Computability.Pds.Wire.Defs

/-!
# Raw query packing on a machine: declaration and letter records from raw bits

[`Raw`](../Raw/Defs.lean) specifies what a raw Boolean query packs to: `rawQuery` decodes it and
`preparedRegions` lays its regions out as `Store.queryFrame` does. This module starts the
**machine** that performs that packing. Its first tranche reads the actual raw bits of
`Encode.encQuery` and writes the first two regions the prepared frame needs — the declaration
records `stateStore q.states` and the letter records `letterStore q.letters` — onto record stacks,
then hands control to the grammar's own entry for the next field, the rule list, with the
unread bits on the input stack.

## The machine

`packProgram` is a `Turing.TM2` program over the stacks `Grammar.Stk ⊕ Dst`: the grammar's input,
echo and counter stacks, with the alphabets the grammar gives them, and two record stacks of
`Store.WSym`. The grammar's part is not reimplemented. At every label `.q l` the program runs
`qStmt l` through `Wire.extStmt`, and `qStmt l` **is** [#7500's](../Grammar/Defs.lean)
`queryProgram l`, relabelled — except at the two list loops whose continuations are re-routed:
the declaration list's loop exits to the record writer `.cv .decl` instead of the letter list,
and the letter list's loop exits to `.cv .letr` instead of the rule list. So the fields read the
bits with the kernels and the validity proofs of #7500, echoing what they consume onto the output
stack, reversed.

## The record writer

Echoed bits are the encoding, reversed, so a list's echo, popped one bit pair at a time, gives
the list's tokens last first. `cvStmt d` pops one pair per transition and pushes its token onto
the record stack `d` — and, after a terminator `s`, the record separator — so when the echo is
exhausted the record stack holds `Store.splitToks` of the field's tokens, **in order**, the list's
own length prefix on top. `spStmt d` strips that prefix (its `u`s, its `s` and its separator) and
jumps to the next field's entry. Every element the declaration and letter lists hold ends in its
one terminator, so `splitToks` of the elements is exactly the record store: `stateStore` for the
declarations, `letterStore` for the letters. The writer is the same statement for both lists,
parameterized by the record stack and its continuation.

## Malformed input

The writer only ever runs on an echo the grammar's fields accepted. Odd, truncated and
malformed bits are rejected **inside** the field that reads them, by #7500's own rejection
theorems, carried over to this machine by the wiring's `runs_halted`.

**Not claimed.** The rule list, the edges, the finals, the queried state and the stack word are
not packed here; the program continues into the grammar's own rule-list reader and nothing is
proved about what it does there. No validity check (`Checker.valid`) is run, and no frame is
assembled on one stack.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Pack

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Wire
open Turing

/-! ## Stacks, labels, configurations -/

/-- The record stacks the packer writes. -/
inductive Dst where
  /-- The declaration records, `stateStore q.states`. -/
  | decl
  /-- The letter records, `letterStore q.letters`. -/
  | letr
  deriving DecidableEq, Repr

instance : Fintype Dst where
  elems := {.decl, .letr}
  complete := by intro x; cases x <;> simp

/-- The packer's stacks: the grammar's, and the record stacks. -/
abbrev PStk := Stk ⊕ Dst

/-- The packer's alphabets: the grammar's on its stacks, `WSym` on the record stacks. -/
abbrev palph : PStk → Type := extAlph alph fun _ : Dst => WSym

/-- The packer's labels: the grammar's, the record writer's, and the prefix stripper's. -/
inductive PLbl where
  /-- A label of the grammar's query reader. -/
  | q (l : QLbl)
  /-- The record writer, writing onto `d`. -/
  | cv (d : Dst)
  /-- The prefix stripper on `d`. -/
  | sp (d : Dst)
  deriving DecidableEq, Repr

instance : Fintype PLbl where
  elems := (Finset.univ.image PLbl.q) ∪ (Finset.univ.image PLbl.cv) ∪
    (Finset.univ.image PLbl.sp)
  complete := by
    intro x
    cases x with
    | q l =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨l, by simp⟩)
    | cv d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨d, by simp⟩)
    | sp d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨d, by simp⟩

/-- The configuration with the grammar's stacks as `Grammar.cfg` has them and records `E`. -/
def pcfg (s : St) (l : PLbl) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) : TM2.Cfg palph PLbl St :=
  extCfg E (cfg s l bs o cs)

/-- A halted configuration. -/
def phlt (s : St) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.Cfg palph PLbl St :=
  extCfg E (hlt s bs o cs)

/-- No records yet. -/
def noRec : Dst → List WSym := fun _ => []

/-- **The records the first tranche writes**: the declaration records and the letter records,
the first and fourth regions of `Store.genFrame`. -/
def recs (states : List (Nat ⊕ Nat)) (letters : List Nat) : Dst → List WSym
  | .decl => stateStore states
  | .letr => letterStore letters

/-! ## The grammar's statements, re-routed -/

/-- Where the stripper hands over: the letter list's entry after the declarations, the rule
list's entry after the letters. -/
def spCont : Dst → PLbl
  | .decl => .q (.lst .letters .l1)
  | .letr => .q (.lst .rules .l1)

/-- **The grammar's statement at each label**: `queryProgram`, relabelled into `PLbl`, with
the two list loops exiting to the record writer. -/
def qStmt : QLbl → TM2.Stmt alph PLbl St
  | .lst .states .loop => loopCtr .c0 (.q (lstElem .states)) (.cv .decl)
  | .lst .letters .loop => loopCtr .c0 (.q (lstElem .letters)) (.cv .letr)
  | l => relabel PLbl.q (queryProgram l)

/-- The grammar's side of the packer, **halting** where the packer does its own work: the
machine #7500's success theorems are applied to. -/
def gHalt : PLbl → TM2.Stmt alph PLbl St
  | .q l => qStmt l
  | _ => .halt

/-- The grammar's side, **staying put** where the packer does its own work: the machine
#7500's rejection theorems are applied to. -/
def gStay : PLbl → TM2.Stmt alph PLbl St
  | .q l => qStmt l
  | l => .goto fun _ => l

/-! ## The record writer and the prefix stripper -/

/-- Push one symbol onto the record stack `d`. -/
def pushRec (d : Dst) (x : WSym) (q : TM2.Stmt palph PLbl St) : TM2.Stmt palph PLbl St :=
  .push (.inr d) (fun _ => x) q

/-- Pop one echoed bit into the state: `got b`, or `accept` when the echo is exhausted, or
`reject` when a pair is cut in half. -/
def popEcho (none : St) (q : TM2.Stmt palph PLbl St) : TM2.Stmt palph PLbl St :=
  .pop (.inl .out) (fun _ v => match v with | some b => .got b | Option.none => none) q

/-- Reset the state and come back for the next pair. -/
def cvNext (d : Dst) : TM2.Stmt palph PLbl St := .load (fun _ => .start) (.goto fun _ => .cv d)

/-- **One echoed pair, one token.** The echo is reversed, so the pair's second bit is on top:
`b₂ = false` is `u` (`00`) or `l` (`10`), `b₂ = true` is `s` (`01`) or `r` (`11`). A
terminator is pushed with the record separator below it. An exhausted echo goes to the
stripper. -/
def cvStmt (d : Dst) : TM2.Stmt palph PLbl St :=
  popEcho .accept
    (.branch (fun s => s == .accept) (.load (fun _ => .start) (.goto fun _ => .sp d))
      (.branch (fun s => s == .got false)
        (popEcho .reject
          (.branch (fun s => s == .got false) (pushRec d (.tok .u) (cvNext d))
            (.branch (fun s => s == .got true) (pushRec d (.tok .l) (cvNext d)) .halt)))
        (popEcho .reject
          (.branch (fun s => s == .got false)
            (pushRec d .sep (pushRec d (.tok .s) (cvNext d)))
            (.branch (fun s => s == .got true) (pushRec d (.tok .r) (cvNext d)) .halt)))))

/-- **Strip the list's length prefix** off the top of the record stack: one `u` per
transition, then the terminator and its separator together, then the next field. -/
def spStmt (d : Dst) : TM2.Stmt palph PLbl St :=
  .pop (.inr d)
    (fun _ v => match v with
      | some (.tok .u) => .start
      | some (.tok .s) => .term
      | _ => .reject)
    (.branch (fun s => s == .start) (.goto fun _ => .sp d)
      (.branch (fun s => s == .term)
        (.pop (.inr d) (fun _ _ => .start) (.goto fun _ => spCont d))
        .halt))

/-- **The packer.** -/
def packProgram : PLbl → TM2.Stmt palph PLbl St
  | .q l => extStmt _ (qStmt l)
  | .cv d => cvStmt d
  | .sp d => spStmt d

/-- The packer's entry: the grammar's own, the declaration list. -/
def packEntry : PLbl := .q (.lst .states .l1)

/-- **The packer as a bundled finite machine.** Its input stack holds `Bool`, so
`Turing.initList` starts it on raw bits. -/
def packer : FinTM2 where
  K := PStk
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := palph
  Λ := PLbl
  main := packEntry
  σ := St
  initialState := .start
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := packProgram

/-! ## The fields, at the packer's labels -/

/-- A declared state, read by #7500's tag and number kernels. -/
def fPState : Field PLbl (Nat ⊕ Nat) :=
  tagF (unaryF (.q (.num .sn .p1)) (.q (.lst .states .loop)))
    (unaryF (.q (.num .sn .p1)) (.q (.lst .states .loop))) (.q (.tag .st .p1))

/-- The declaration list, exiting to the record writer. -/
def fPStates : Field PLbl (List (Nat ⊕ Nat)) :=
  listF fPState .c0 (.q (.lst .states .l1)) (.cv .decl)

/-- A declared letter. -/
def fPLetter : Field PLbl Nat := unaryF (.q (.num .le .p1)) (.q (.lst .letters .loop))

/-- The letter list, exiting to the record writer. -/
def fPLetters : Field PLbl (List Nat) :=
  listF fPLetter .c0 (.q (.lst .letters .l1)) (.cv .letr)

/-- **What the first tranche reads**: the declarations, then the letters. -/
def specHead : List Bool → Option ((List (Nat ⊕ Nat) × List Nat) × List Bool) :=
  prodSpec (decListB specState) (decListB specNum)

/-- What the record writer and stripper cost on a list of `n` elements whose encoding has
`T` tokens: one transition per token, one for the exhausted echo, one per prefix unit and one
for the terminator. -/
def writeCost (T n : Nat) : Nat := T + 1 + (n + 1)

/-- **The tranche's exact transitions**: each field as #7500 charges it, then its writer. -/
def packCost (states : List (Nat ⊕ Nat)) (letters : List Nat) : Nat :=
  costListB costStateB states + writeCost (encListWith encState states).length states.length
    + (costListB costNum letters + writeCost (encListWith encNat letters).length letters.length)

/-- **What a query's encoding holds after its declarations and letters**: the rule list, the
edges, the finals, the queried state and the stack word — the bits the tranche leaves unread. -/
def tailToks (q : Query) : List Tok :=
  encListWith encRule q.rules ++ encListWith encEdge q.edges ++ encListWith encState q.final ++
    encState q.queryState ++ encListWith encNat q.stack

end Silmaril.Computability.Pds.Pack

end
