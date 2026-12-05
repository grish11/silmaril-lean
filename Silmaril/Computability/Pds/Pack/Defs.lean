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

## The edge region

The third tranche continues from the edge list's entry. `Store.edgeStore` needs a separator
after each **whole** edge, which a list echo cannot delimit, so the writer runs once per edge:
the count's echo is dropped (`dropStmt`), each edge's obligation list exits to `.ew`, which
writes that edge's echo onto scratch (`tokStmt`), moves it reversed onto an accumulator and
pushes the separator (`xferStmt`), and the list's exhausted loop moves the accumulator once more
onto the edge stack (`xferStmt`), restoring record order, before the final-state field's entry.
The edges are written **as read**: obligation order and duplicates are kept; validity is a later
phase.

## The whole syntax

The fourth tranche packs the finals (the record writer and stripper, as for the declarations),
the queried state (the same writer, `cvGen`, with no stripper — one state has no count) and the
stack word (the token writer, as for the rules), then runs #7500's complete-input check,
continuing (`finishTo`) to the syntax-success label `ok`.

## Physical assembly

From `ok` — reached only when the input is exhausted — the regions are moved onto one record
stack, `frame`, bottom up: each region reversed onto scratch and reversed again onto the frame
(`xferStmt`, labels `a1`, `a2`), the marks `frameOf` places pushed between them (`asmNext`), so
the frame stack ends holding `Store.queryFrame` and every other stack is empty at the handoff
label `hand`, which halts in `accept`.

**Not claimed.** No validity check (`Checker.valid`) is run: a syntactically complete but
invalid query is assembled too. Handing the frame to `wProgram` is a separate phase.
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
  /-- Scratch: one edge's tokens, in order. -/
  | tmp
  /-- The edge accumulator: the records written so far, reversed. -/
  | acc
  /-- The edge records, `edgeStore q.edges`. -/
  | edge
  /-- The final-state records, `stateStore q.final`. -/
  | fin
  /-- The queried state's record, `stateStore [q.queryState]`. -/
  | root
  /-- The stack word, `wordSyms q.stack`. -/
  | word
  /-- **The assembled frame**: `queryFrame`, on one stack. -/
  | frame
  deriving DecidableEq, Repr

instance : Fintype Dst where
  elems := {.decl, .letr, .rule, .tmp, .acc, .edge, .fin, .root, .word, .frame}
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
  /-- Drop the edge list's count echo. -/
  | ez
  /-- One whole edge's echo, onto the scratch stack. -/
  | ew
  /-- The scratch stack onto the accumulator, then the record separator. -/
  | ex
  /-- The accumulator onto the edge stack, restoring record order. -/
  | ef
  /-- The queried state's echo, onto its record stack. -/
  | cr
  /-- The stack word's echo, onto its stack. -/
  | tw
  /-- **Syntax success**: every field read and written, the input exhausted. -/
  | ok
  /-- Assembly: a region, reversed, onto scratch. -/
  | a1 (d : Dst)
  /-- Assembly: scratch, reversed again, onto the frame. -/
  | a2 (d : Dst)
  /-- **The handoff**: the frame assembled, every other stack empty. -/
  | hand
  deriving DecidableEq, Repr

instance : Fintype PLbl where
  elems := (Finset.univ.image PLbl.q) ∪ (Finset.univ.image PLbl.cv) ∪
    (Finset.univ.image PLbl.sp) ∪ (Finset.univ.image PLbl.a1) ∪ (Finset.univ.image PLbl.a2) ∪
    {PLbl.tk, PLbl.ez, PLbl.ew, PLbl.ex, PLbl.ef, PLbl.cr, PLbl.tw, PLbl.ok, PLbl.hand}
  complete := by
    intro x
    cases x with
    | q l =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, by simp⟩))))
    | cv d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨d, by simp⟩))))
    | sp d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨d, by simp⟩)))
    | a1 d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨d, by simp⟩))
    | a2 d =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨d, by simp⟩)
    | hand => simp
    | tk => simp
    | ez => simp
    | ew => simp
    | ex => simp
    | ef => simp
    | cr => simp
    | tw => simp
    | ok => simp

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
  | _ => []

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
  | _ => []

/-- **The records the third tranche adds**: the edge records next to the earlier regions. -/
def recs4 (states : List (Nat ⊕ Nat)) (letters : List Nat) (rules : List (Rule Nat Nat))
    (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) : Dst → List WSym
  | .decl => stateStore states
  | .letr => letterStore letters
  | .rule => ruleRegion rules
  | .edge => edgeStore edges
  | _ => []

/-! ## The grammar's statements, re-routed -/

/-- Where the stripper hands over: the letter list's entry after the declarations, the rule
list's entry after the letters. -/
def spCont : Dst → PLbl
  | .decl => .q (.lst .letters .l1)
  | .letr => .q (.lst .rules .l1)
  | .fin => .q (.tag .qs .p1)
  | _ => .q (.lst .edges .l1)

/-- **The complete-input check**, as #7500's `finishStmt` makes it, but continuing: an empty
input goes on to `next`, anything left over halts in `reject`. -/
def finishTo (next : PLbl) : TM2.Stmt alph PLbl St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .start
      | some _ => .reject)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt (TM2.Stmt.goto fun _ => next))

/-- **The grammar's statement at each label**: `queryProgram`, relabelled into `PLbl`, with
the two list loops exiting to the record writer. -/
def qStmt : QLbl → TM2.Stmt alph PLbl St
  | .lst .states .loop => loopCtr .c0 (.q (lstElem .states)) (.cv .decl)
  | .lst .letters .loop => loopCtr .c0 (.q (lstElem .letters)) (.cv .letr)
  | .lst .rules .loop => loopCtr .c0 (.q (lstElem .rules)) .tk
  | .lst .edges .l2 => numSecondCtr .c0 (.q (.lst .edges .l1)) .ez
  | .lst .edges .loop => loopCtr .c0 (.q (lstElem .edges)) .ef
  | .lst .etargets .loop => loopCtr .c1 (.q (lstElem .etargets)) .ew
  | .lst .final .loop => loopCtr .c0 (.q (lstElem .final)) (.cv .fin)
  | .num .qn .p2 => numSecond (.q (.num .qn .p1)) .cr
  | .lst .stack .loop => loopCtr .c0 (.q (lstElem .stack)) .tw
  | .done => finishTo .ok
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
def cvGen (d : Dst) (self exit : PLbl) : TM2.Stmt palph PLbl St :=
  let next : TM2.Stmt palph PLbl St := .load (fun _ => .start) (.goto fun _ => self)
  popEcho .accept
    (.branch (fun s => s == .accept) (.load (fun _ => .start) (.goto fun _ => exit))
      (.branch (fun s => s == .got false)
        (popEcho .reject
          (.branch (fun s => s == .got false) (pushRec d (.tok .u) next)
            (.branch (fun s => s == .got true) (pushRec d (.tok .l) next) .halt)))
        (popEcho .reject
          (.branch (fun s => s == .got false)
            (pushRec d .sep (pushRec d (.tok .s) next))
            (.branch (fun s => s == .got true) (pushRec d (.tok .r) next) .halt)))))

/-- The record writer of a counted list: its own label, then the prefix stripper. -/
def cvStmt (d : Dst) : TM2.Stmt palph PLbl St := cvGen d (.cv d) (.sp d)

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

/-- **Drop the echo**: pop the output stack to empty, then go to `cont`. -/
def dropStmt (self cont : PLbl) : TM2.Stmt palph PLbl St :=
  .pop (.inl .out) (fun _ v => match v with | Option.none => .accept | some _ => .start)
    (.branch (fun s => s == .accept) (.load (fun _ => .start) (.goto fun _ => cont))
      (.goto fun _ => self))

/-- A record symbol, carried in the state across one transition: the four tokens and the
separator. Anything else — and an empty stack — reads as `reject`, the transfer's end. -/
def symSt : Option WSym → St
  | some (.tok .u) => .start
  | some (.tok .s) => .term
  | some (.tok .l) => .got false
  | some (.tok .r) => .got true
  | some .sep => .accept
  | _ => .reject

/-- The symbol a state carries back. -/
def stSym : St → WSym
  | .start => .tok .u
  | .term => .tok .s
  | .got false => .tok .l
  | .got true => .tok .r
  | _ => .sep

/-- The symbols the transfer carries: the four tokens and the separator. -/
def Plain (x : WSym) : Prop := ∃ t, x = .tok t ∨ x = .sep

/-- **Move a record stack onto another, one symbol a transition, reversing it**; when the
source is exhausted, run `fin`. -/
def xferStmt (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St) :
    TM2.Stmt palph PLbl St :=
  .pop (.inr src) (fun _ v => symSt v)
    (.branch (fun s => s == .reject) fin
      (.push (.inr dst) stSym (.load (fun _ => .start) (.goto fun _ => self))))

/-- Go to the assembly of region `d`. -/
def goA1 (d : Dst) : TM2.Stmt palph PLbl St := .load (fun _ => .start) (.goto fun _ => .a1 d)

/-- **What follows a region onto the frame**: the marks `frameOf` places above it, then the
next region — the frame is built bottom up, from the finals to the declarations. -/
def asmNext : Dst → TM2.Stmt palph PLbl St
  | .fin => pushRec .frame .ssep (goA1 .root)
  | .root => pushRec .frame .zmark (pushRec .frame .ssep (goA1 .word))
  | .word => pushRec .frame .vmark (pushRec .frame .ssep (goA1 .letr))
  | .letr => pushRec .frame .ssep (goA1 .rule)
  | .rule => pushRec .frame .ssep (goA1 .edge)
  | .edge => pushRec .frame .ssep (goA1 .decl)
  | _ => .load (fun _ => .start) (.goto fun _ => .hand)

/-- **The packer.** -/
def packProgram : PLbl → TM2.Stmt palph PLbl St
  | .q l => extStmt _ (qStmt l)
  | .cv d => cvStmt d
  | .sp d => spStmt d
  | .tk => tokStmt .rule .tk (.q (.lst .edges .l1))
  | .ez => dropStmt .ez (.q (.lst .edges .loop))
  | .ew => tokStmt .tmp .ew .ex
  | .ex => xferStmt .tmp .acc .ex
      (pushRec .acc .sep (.load (fun _ => .start) (.goto fun _ => .q (.lst .edges .loop))))
  | .ef => xferStmt .acc .edge .ef
      (.load (fun _ => .start) (.goto fun _ => .q (.lst .final .l1)))
  | .cr => cvGen .root .cr (.q (.lst .stack .l1))
  | .tw => tokStmt .word .tw (.q .done)
  | .ok => pushRec .frame .ssep (goA1 .fin)
  | .a1 d => xferStmt d .tmp (.a1 d) (.load (fun _ => .start) (.goto fun _ => .a2 d))
  | .a2 d => xferStmt .tmp .frame (.a2 d) (asmNext d)
  | .hand => .load (fun _ => .accept) .halt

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

/-- An edge's source state. -/
def fPESrc : Field PLbl (Nat ⊕ Nat) :=
  tagF (unaryF (.q (.num .en .p1)) (.q (.num .ew .p1)))
    (unaryF (.q (.num .en .p1)) (.q (.num .ew .p1))) (.q (.tag .es .p1))

/-- One obligation state of an edge. -/
def fPETgt : Field PLbl (Nat ⊕ Nat) :=
  tagF (unaryF (.q (.num .etn .p1)) (.q (.lst .etargets .loop)))
    (unaryF (.q (.num .etn .p1)) (.q (.lst .etargets .loop))) (.q (.tag .ets .p1))

/-- **One whole edge**: source, letter, and its counted obligation list on `c1`, **exiting to
the per-edge writer** instead of the edge list's loop. -/
def fPEdge : Field PLbl EdgeTuple :=
  prodF fPESrc (prodF (unaryF (.q (.num .ew .p1)) (.q (.lst .etargets .l1)))
    (listF fPETgt .c1 (.q (.lst .etargets .l1)) .ew))

/-- What the edge tranche reads: a count, then that many edges. -/
def specEdges : List Bool → Option (List EdgeTuple × List Bool) := decListB fPEdge.spec

/-- The edge a query declares, as the tuple the grammar reads. -/
def edgeTuple (e : Saturation.Edge (Nat ⊕ Nat) Nat) : EdgeTuple :=
  (e.source, (e.letter, e.targets))

/-- One edge's transitions after the loop dispatches it: the dispatch, #7500's charge for the
edge, the writer onto scratch, and the transfer onto the accumulator with its separator. -/
def edgeStepCost (e : EdgeTuple) : Nat :=
  1 + fPEdge.cost e + 2 * ((encEdge (toEdge e)).length + 1)

/-- The loop's transitions over a list of edges. -/
def edgeLoopCost : List EdgeTuple → Nat
  | [] => 0
  | e :: es => edgeStepCost e + edgeLoopCost es

/-- **The edge tranche's exact transitions**: the count read and its echo dropped, the loop,
the exhausted dispatch, and the accumulator moved onto the edge stack. -/
def edgesCost (es : List EdgeTuple) : Nat :=
  (2 * es.length + 2) + (2 * es.length + 3) + edgeLoopCost es
    + (1 + ((edgeStore (es.map toEdge)).length + 1))

/-- What all three tranches read: declarations, letters, rules and edges. -/
def specHead4 : List Bool →
    Option ((((List (Nat ⊕ Nat) × List Nat) × List RuleTuple) × List EdgeTuple)
      × List Bool) :=
  prodSpec specHead3 specEdges

/-- **What a query's encoding holds after its edges**: the finals, the queried state and the
stack word. -/
def finalTailToks (q : Query) : List Tok :=
  encListWith encState q.final ++ encState q.queryState ++ encListWith encNat q.stack

/-- The final-state list, exiting to the record writer. -/
def fPFinals : Field PLbl (List (Nat ⊕ Nat)) :=
  listF (tagF (unaryF (.q (.num .fn .p1)) (.q (.lst .final .loop)))
      (unaryF (.q (.num .fn .p1)) (.q (.lst .final .loop))) (.q (.tag .fs .p1)))
    .c0 (.q (.lst .final .l1)) (.cv .fin)

/-- The queried state, exiting to its record writer. -/
def fPRoot : Field PLbl (Nat ⊕ Nat) :=
  tagF (unaryF (.q (.num .qn .p1)) .cr) (unaryF (.q (.num .qn .p1)) .cr) (.q (.tag .qs .p1))

/-- The stack word, exiting to the token writer. -/
def fPWord : Field PLbl (List Nat) :=
  listF (unaryF (.q (.num .ku .p1)) (.q (.lst .stack .loop))) .c0 (.q (.lst .stack .l1)) .tw

/-- What the last tranche reads: the finals, the queried state and the stack word. -/
def specTail :
    List Bool → Option ((List (Nat ⊕ Nat) × ((Nat ⊕ Nat) × List Nat)) × List Bool) :=
  prodSpec fPFinals.spec (prodSpec fPRoot.spec fPWord.spec)

/-- **The whole syntax**: everything the packer reads. -/
def specAll (bs : List Bool) :
    Option (((((List (Nat ⊕ Nat) × List Nat) × List RuleTuple) × List EdgeTuple) ×
      (List (Nat ⊕ Nat) × ((Nat ⊕ Nat) × List Nat))) × List Bool) :=
  prodSpec specHead4 specTail bs

/-- The last tranche's exact transitions: the finals and their writer, the queried state and its
writer, the stack word and its writer, and the complete-input check. -/
def tailCost (fs : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) (w : List Nat) : Nat :=
  (fPFinals.cost fs + writeCost (encListWith encState fs).length fs.length)
    + (fPRoot.cost x + ((encState x).length + 1))
    + (fPWord.cost w + ((encListWith encNat w).length + 1)) + 1

/-- **Every region of the prepared frame**, as the packer leaves them at syntax success. -/
def recsAll (q : Query) : Dst → List WSym
  | .decl => stateStore q.states
  | .letr => letterStore q.letters
  | .rule => ruleRegion q.rules
  | .edge => edgeStore q.edges
  | .fin => stateStore q.final
  | .root => stateStore [q.queryState]
  | .word => wordSyms q.stack
  | _ => []

/-- The prepared frame, **assembled from record regions**: `Store.queryFrame`'s layout with each
region read off `R`. -/
def frameOf (R : Dst → List WSym) (trailer : List WSym) : List WSym :=
  R .decl ++ WSym.ssep :: (R .edge ++ WSym.ssep :: (R .rule ++ WSym.ssep :: (R .letr ++ WSym.ssep
    :: (WSym.vmark :: (R .word ++ WSym.ssep :: WSym.zmark :: (R .root ++ WSym.ssep
      :: (R .fin ++ WSym.ssep :: trailer)))))))

/-- The packer's exact transitions on a query's encoding, to syntax success. -/
def fullCost (q : Query) : Nat :=
  packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
    + edgesCost (q.edges.map edgeTuple) + tailCost q.final q.queryState q.stack

/-- The query a complete read denotes. -/
def queryOf (t : ((((List (Nat ⊕ Nat) × List Nat) × List RuleTuple) × List EdgeTuple) ×
    (List (Nat ⊕ Nat) × ((Nat ⊕ Nat) × List Nat)))) : Query where
  states := t.1.1.1.1
  letters := t.1.1.1.2
  rules := t.1.1.2.map toRule
  edges := t.1.2.map toEdge
  final := t.2.1
  queryState := t.2.2.1
  stack := t.2.2.2

/-- The seven regions of the prepared frame. -/
def regionD : Dst → Bool
  | .decl | .letr | .rule | .edge | .fin | .root | .word => true
  | _ => false

/-- **The assembly's state**: the frame stack holds `F`, the regions not yet moved (`m d =
false`) hold `R`, everything else is empty. -/
def asmState (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) : Dst → List WSym :=
  fun d => if d = .frame then F else if regionD d && !m d then R d else []

/-- The assembly's exact transitions: the first mark, then two transfers and one transition
of each region's exhausted source, per region. -/
def asmCost (R : Dst → List WSym) : Nat :=
  1 + ((2 * (R .fin).length + 2) + (2 * (R .root).length + 2) + (2 * (R .word).length + 2)
    + (2 * (R .letr).length + 2) + (2 * (R .rule).length + 2) + (2 * (R .edge).length + 2)
    + (2 * (R .decl).length + 2))

/-- **The handoff's stacks**: the frame, and nothing else. -/
def handE (F : List WSym) : Dst → List WSym := Function.update noRec .frame F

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
