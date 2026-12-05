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

## The rule region

The second tranche continues from the rule list's entry. #7500's rule list — rules on `c0`,
targets on `c1`, replacement words on `c2` — exits to `tokStmt`, a plain token writer: the
region `Store.genFrame` reads for the rules is the counted canonical rule list token for token
(`ruleRegion`), with no separators and no marks, so the echo is written back pair for token and
the count is kept. Control then reaches the edge list's entry.

**Not claimed.** The edges, the finals, the queried state and the stack word are not packed
here; the program continues into the grammar's own edge-list reader and nothing is proved about
what it does there. No validity check (`Checker.valid`) is run, and no frame is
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
  /-- The rule region, `(encListWith encRule q.rules).map WSym.tok`. -/
  | rule
  deriving DecidableEq, Repr

instance : Fintype Dst where
  elems := {.decl, .letr, .rule}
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
  /-- The rule region's token writer. -/
  | tk
  deriving DecidableEq, Repr

instance : Fintype PLbl where
  elems := (Finset.univ.image PLbl.q) ∪ (Finset.univ.image PLbl.cv) ∪
    (Finset.univ.image PLbl.sp) ∪ {PLbl.tk}
  complete := by
    intro x
    cases x with
    | q l =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl ⟨l, by simp⟩))
    | cv d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨d, by simp⟩))
    | sp d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨d, by simp⟩)
    | tk => simp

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
  | .rule => []

/-- **The rule region**, exactly as `Store.genFrame` (and so `Raw.preparedRegions`) lays it
out: the counted canonical rule list, token for token, with no separator and no mark. -/
def ruleRegion (rules : List (Rule Nat Nat)) : List WSym :=
  (encListWith encRule rules).map WSym.tok

/-- **The records the second tranche adds**: the rule region next to the first tranche's. -/
def recs3 (states : List (Nat ⊕ Nat)) (letters : List Nat) (rules : List (Rule Nat Nat)) :
    Dst → List WSym
  | .decl => stateStore states
  | .letr => letterStore letters
  | .rule => ruleRegion rules

/-! ## The grammar's statements, re-routed -/

/-- Where the stripper hands over: the letter list's entry after the declarations, the rule
list's entry after the letters. -/
def spCont : Dst → PLbl
  | .decl => .q (.lst .letters .l1)
  | .letr => .q (.lst .rules .l1)
  | .rule => .q (.lst .edges .l1)

/-- **The grammar's statement at each label**: `queryProgram`, relabelled into `PLbl`, with
the two list loops exiting to the record writer. -/
def qStmt : QLbl → TM2.Stmt alph PLbl St
  | .lst .states .loop => loopCtr .c0 (.q (lstElem .states)) (.cv .decl)
  | .lst .letters .loop => loopCtr .c0 (.q (lstElem .letters)) (.cv .letr)
  | .lst .rules .loop => loopCtr .c0 (.q (lstElem .rules)) .tk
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

/-- **The plain token writer**: the same echo, one pair a transition, but each token pushed
alone — no separator — because the region it writes is a token string, not a record store.
`self` is its own label and `cont` where it goes when the echo is exhausted. -/
def tokStmt (d : Dst) (self cont : PLbl) : TM2.Stmt palph PLbl St :=
  let next : TM2.Stmt palph PLbl St := .load (fun _ => .start) (.goto fun _ => self)
  popEcho .accept
    (.branch (fun s => s == .accept) (.load (fun _ => .start) (.goto fun _ => cont))
      (.branch (fun s => s == .got false)
        (popEcho .reject
          (.branch (fun s => s == .got false) (pushRec d (.tok .u) next)
            (.branch (fun s => s == .got true) (pushRec d (.tok .l) next) .halt)))
        (popEcho .reject
          (.branch (fun s => s == .got false) (pushRec d (.tok .s) next)
            (.branch (fun s => s == .got true) (pushRec d (.tok .r) next) .halt)))))

/-- **The packer.** -/
def packProgram : PLbl → TM2.Stmt palph PLbl St
  | .q l => extStmt _ (qStmt l)
  | .cv d => cvStmt d
  | .sp d => spStmt d
  | .tk => tokStmt .rule .tk (.q (.lst .edges .l1))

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

/-- A rule's replacement-word entry, read by #7500's number kernel on counter `c2`. -/
def fPPush : Field PLbl Nat := unaryF (.q (.num .pu .p1)) (.q (.lst .push .loop))

/-- A rule target: its location and its counted replacement word. -/
def fPTarget : Field PLbl TargetTuple :=
  prodF (unaryF (.q (.num .lc .p1)) (.q (.lst .push .l1)))
    (listF fPPush .c2 (.q (.lst .push .l1)) (.q (.lst .targets .loop)))

/-- A rule: its source, its popped letter and its counted target list on counter `c1`. -/
def fPRule : Field PLbl RuleTuple :=
  prodF (unaryF (.q (.num .rs .p1)) (.q (.num .rp .p1)))
    (prodF (unaryF (.q (.num .rp .p1)) (.q (.lst .targets .l1)))
      (listF fPTarget .c1 (.q (.lst .targets .l1)) (.q (.lst .rules .loop))))

/-- **The rule list**, exiting to the token writer. -/
def fPRules : Field PLbl (List RuleTuple) := listF fPRule .c0 (.q (.lst .rules .l1)) .tk

/-- What the rule tranche reads. -/
def specRules : List Bool → Option (List RuleTuple × List Bool) := fPRules.spec

/-- **The rule tranche's exact transitions**: #7500's charge for the list, then one writer
transition per token and one for the exhausted echo. -/
def ruleCost (rs : List RuleTuple) : Nat :=
  fPRules.cost rs + ((encListWith encRule (rs.map toRule)).length + 1)

/-- The rule a query declares, as the tuple the grammar reads. -/
def ruleTuple (r : Rule Nat Nat) : RuleTuple :=
  (r.source, (r.pop, r.targets.map fun t => (t.location, t.push)))

/-- What both tranches read: the declarations, the letters and the rules. -/
def specHead3 : List Bool →
    Option (((List (Nat ⊕ Nat) × List Nat) × List RuleTuple) × List Bool) :=
  prodSpec specHead specRules

/-- **What a query's encoding holds after its rules**: the edges, the finals, the queried state
and the stack word — the bits the second tranche leaves unread. -/
def edgeTailToks (q : Query) : List Tok :=
  encListWith encEdge q.edges ++ encListWith encState q.final ++ encState q.queryState ++
    encListWith encNat q.stack

/-- **What a query's encoding holds after its declarations and letters**: the rule list, the
edges, the finals, the queried state and the stack word — the bits the tranche leaves unread. -/
def tailToks (q : Query) : List Tok :=
  encListWith encRule q.rules ++ encListWith encEdge q.edges ++ encListWith encState q.final ++
    encState q.queryState ++ encListWith encNat q.stack

end Silmaril.Computability.Pds.Pack

end
