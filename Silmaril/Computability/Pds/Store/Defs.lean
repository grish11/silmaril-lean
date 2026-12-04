module

public import Silmaril.Computability.Pds.Saturation.Defs
public import Silmaril.Computability.Pds.Encode.Defs
public import Silmaril.Computability.Pds.Machine.Defs
public import Silmaril.Computability.Pds.Stage.Defs

/-!
# A mutable work store for the saturation table

Every machine in this region so far **reads**: a pass hands its successor the encoding it was
given, with every counter clear. Saturation does not read — it *accumulates*, and the table it
accumulates is exponentially large in the input. This topic is the work store that holds it, as
a real `Turing.FinTM2`.

## The representation

A **record** is a token string — for the saturation table, `Encode.encEdge e`, the encoding of
one automaton edge. The store is a stack of records, each terminated by a separator:

```
storeSyms [r₁, r₂, …] = r₁ ++ [sep] ++ r₂ ++ [sep] ++ …
```

Nothing is a unary tally. A record's length is polynomial in the query (an edge's encoding is
its source, its letter and its obligation list, each a unary index below the state count), and
the store holds as many records as the saturation derives — so the store's **length** is what
grows exponentially, never the height of a counter. That is the point: the machine's storage is
serialized work, and every operation below costs a polynomial in the storage it is handed.

## The operations

`find` scans the store for the record on the key stack; `insert` is `find` followed by an
append when it was absent, so the store afterwards is `List.insert`'s result — which is exactly
what the charged cost model's `unionC` does one edge at a time. `union` runs `insert` once per
record on the candidate stack, and the store it leaves is the saturation round's edge set, member
for member (`Thms.union_satStep`).

Six stacks, fifteen labels, and one state record of twenty-four values. Each transition pops at
most one symbol from one stack and pushes at most one onto two others, which is what `TM2.Stmt`
gives in a single label-to-label step: comparing two stacks' heads is **one** transition, not a
protocol.

No reachability claim and no complexity-class claim: this is the store and its operations, with
a simulation theorem against `Saturation`'s set model and explicit transition bounds. The
checker's saturation loop is not built here, and the embedding into the validator machine of
[the clause topic](../Clause/Defs.lean) is stated, not performed.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## The alphabet, the stacks, the labels and the state -/

/-- The store's alphabet: the tokens a record is made of, and the separator that ends one. -/
inductive WSym where
  /-- The end of a record. -/
  | sep
  /-- One token of a record. -/
  | tok (t : Tok)
  deriving DecidableEq, Repr

instance : Fintype WSym where
  elems := {.sep, .tok .u, .tok .s, .tok .l, .tok .r}
  complete := by
    intro x
    cases x with
    | sep => simp
    | tok t => cases t <;> simp

instance : Inhabited WSym := ⟨.sep⟩

/-- The machine's six stacks. -/
inductive WStk where
  /-- The record being looked up. -/
  | key
  /-- The key's symbols already consumed, reversed. -/
  | kbk
  /-- **The store**: the records, each terminated by a separator. -/
  | str
  /-- The part of the store already scanned, reversed. -/
  | sbk
  /-- The records still to be inserted. -/
  | cand
  /-- One candidate's symbols, reversed, while it is moved onto the key. -/
  | cbk
  deriving DecidableEq, Repr

instance : Fintype WStk where
  elems := {.key, .kbk, .str, .sbk, .cand, .cbk}
  complete := by intro x; cases x <;> simp

/-- Every stack holds the same alphabet, so a configuration's stacks are a function
`WStk → List WSym` and `Function.update` is all a frame argument needs. -/
@[reducible] def wAlph : WStk → Type := fun _ => WSym

instance : Fintype (wAlph .key) := inferInstanceAs (Fintype WSym)

instance (k : WStk) : DecidableEq (wAlph k) := inferInstanceAs (DecidableEq WSym)

/-- The machine's labels. -/
inductive WLbl where
  /-- Pop the next key symbol. -/
  | cmp
  /-- A key symbol in hand: pop the store's next symbol and compare. -/
  | srd
  /-- The key ran out: the record must end here. -/
  | kend
  /-- This record is not the key: consume the rest of it. -/
  | skip
  /-- Put the key back for the next record. -/
  | nkey
  /-- Put the key back, the scan being over. -/
  | fkey
  /-- Put the store back. -/
  | fstr
  /-- The verdict: continue, or append the key. -/
  | ans
  /-- Start the appended record. -/
  | sep0
  /-- Move the key aside to append it in order. -/
  | mv1
  /-- Append it, keeping the key. -/
  | mv2
  /-- The operation's exit: drop the key, then take the next candidate. -/
  | loop
  /-- Move one candidate record aside. -/
  | next
  /-- Put it on the key. -/
  | cp2
  /-- No candidates left. -/
  | over
  deriving DecidableEq, Repr

instance : Fintype WLbl where
  elems := {.cmp, .srd, .kend, .skip, .nkey, .fkey, .fstr, .ans, .sep0, .mv1, .mv2, .loop,
    .next, .cp2, .over}
  complete := by intro x; cases x <;> simp

instance : Inhabited WLbl := ⟨.cmp⟩

/-- The machine's state: the symbol in hand, whether the record being compared still agrees
with the key, and whether some record has matched. -/
structure WSt where
  /-- The symbol just popped, or `none` at the end of a stack. -/
  sym : Option WSym
  /-- The record being compared still agrees with the key. -/
  eq : Bool
  /-- A record matched the key. -/
  hit : Bool
  deriving DecidableEq, Repr

instance : Inhabited WSt := ⟨⟨none, true, false⟩⟩

/-- Twenty-four states, which the machine model requires to be finitely many. -/
instance : Fintype WSt :=
  Fintype.ofBijective (fun p : Option WSym × Bool × Bool => (⟨p.1, p.2.1, p.2.2⟩ : WSt))
    (by
      refine ⟨?_, ?_⟩
      · intro a b h
        obtain ⟨a1, a2, a3⟩ := a
        obtain ⟨b1, b2, b3⟩ := b
        simp only [WSt.mk.injEq] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, h.2.1, h.2.2⟩
      · intro w
        exact ⟨(w.sym, w.eq, w.hit), rfl⟩)

/-- A record's symbols are never the separator, which is how the scan finds a record's end. -/
def recSyms (r : List Tok) : List WSym := r.map WSym.tok ++ [WSym.sep]

/-- The store's symbols: the records, each terminated. -/
def storeSyms (rs : List (List Tok)) : List WSym := rs.flatMap recSyms

/-- A key's symbols: the record, with **no** terminator — the key stack running out is what
tells the scan that the key ended. -/
def keySyms (r : List Tok) : List WSym := r.map WSym.tok

/-! ## The statements

Five shapes, each used at several labels: this is the reusable part. -/

section Stmts

/-- Move one symbol from `src` to `dst` and loop; at the end of `src`, update the state with
`upd` and continue at `cont`. -/
def xfer (src dst : WStk) (self cont : WLbl) (upd : WSt → WSt) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.load upd (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self)))

/-- The same, pushing the symbol onto **two** stacks — which is how a record is appended to the
store while the key is kept. -/
def xfer2 (src d1 d2 : WStk) (self cont : WLbl) (upd : WSt → WSt) :
    TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.load upd (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push d1 (fun w => w.sym.getD .sep)
        (TM2.Stmt.push d2 (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- Drop one symbol of `src` and loop; at its end continue at `cont`. -/
def drain (src : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.goto fun _ => self))

/-- Move one record from `src` to `dst`, stopping at its separator — which is dropped. At the
end of `src` continue at `done` instead. -/
def scanRec (src dst : WStk) (self cont done : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => done)
      (TM2.Stmt.branch (fun w => w.sym == some .sep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- The state after the store's symbol is compared with the key symbol in hand: a separator
ends the record while the key still has symbols, so the record is **not** the key. -/
def srdUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some .sep => { sym := some .sep, eq := false, hit := w.hit }
  | some s => { sym := some s, eq := w.eq && (w.sym == some s), hit := w.hit }

/-- The state after the store's symbol is read with the key **exhausted**: a separator here
ends the record exactly where the key ended, so the record matches if every symbol agreed. -/
def kendUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some .sep => { sym := some .sep, eq := w.eq, hit := w.hit || w.eq }
  | some s => { sym := some s, eq := false, hit := w.hit }

/-- The state while the rest of a longer record is consumed. -/
def skipUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some s => { sym := some s, eq := false, hit := w.hit }

end Stmts

/-! ## The machine -/

/-- **The store machine.** `cmp` … `ans` are the lookup; `sep0` … `mv2` the append;
`loop` … `cp2` the candidate loop that runs the pair once per candidate record. -/
def wProgram : WLbl → TM2.Stmt wAlph WLbl WSt
  | .cmp => TM2.Stmt.pop .key (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .kend)
        (TM2.Stmt.push .kbk (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => .srd)))
  | .srd => TM2.Stmt.pop .str srdUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .fkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.goto fun _ => .nkey)
            (TM2.Stmt.goto fun _ => .cmp))))
  | .kend => TM2.Stmt.pop .str kendUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .fkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.branch (fun w => w.eq)
              (TM2.Stmt.goto fun _ => .fkey)
              (TM2.Stmt.goto fun _ => .nkey))
            (TM2.Stmt.goto fun _ => .skip))))
  | .skip => TM2.Stmt.pop .str skipUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .fkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.goto fun _ => .nkey)
            (TM2.Stmt.goto fun _ => .skip))))
  | .nkey => xfer .kbk .key .nkey .cmp (fun w => { sym := none, eq := true, hit := w.hit })
  | .fkey => xfer .kbk .key .fkey .fstr (fun w => { w with sym := none })
  | .fstr => xfer .sbk .str .fstr .ans (fun w => { w with sym := none })
  | .ans => TM2.Stmt.branch (fun w => w.hit)
      (TM2.Stmt.goto fun _ => .loop)
      (TM2.Stmt.goto fun _ => .sep0)
  | .sep0 => TM2.Stmt.push .str (fun _ => .sep) (TM2.Stmt.goto fun _ => .mv1)
  | .mv1 => xfer .key .kbk .mv1 .mv2 (fun w => { w with sym := none })
  | .mv2 => xfer2 .kbk .str .key .mv2 .loop (fun w => { w with sym := none })
  | .loop => drain .key .loop .next
  | .next => scanRec .cand .cbk .next .cp2 .over
  | .cp2 => xfer .cbk .key .cp2 .cmp (fun _ => { sym := none, eq := true, hit := false })
  | .over => TM2.Stmt.halt

/-- **The store machine, bundled.** The key stack is the input and the store is the output:
the operations are run from an explicit configuration, and what they leave on `str` is the
table the next operation reads. -/
def wStore : FinTM2 where
  K := WStk
  k₀ := .key
  k₁ := .str
  Γ := wAlph
  Λ := WLbl
  main := .cmp
  σ := WSt
  initialState := ⟨none, true, false⟩
  m := wProgram

/-! ## Configurations -/

/-- The six stacks, named. -/
def wsk (key kbk str sbk cand cbk : List WSym) : WStk → List WSym
  | .key => key
  | .kbk => kbk
  | .str => str
  | .sbk => sbk
  | .cand => cand
  | .cbk => cbk

/-- A running configuration. -/
def wcfg (l : WLbl) (w : WSt) (s : WStk → List WSym) : TM2.Cfg wAlph WLbl WSt where
  l := some l
  var := w
  stk := s

/-- A halted configuration. -/
def whlt (w : WSt) (s : WStk → List WSym) : TM2.Cfg wAlph WLbl WSt where
  l := none
  var := w
  stk := s

/-- The state a scan starts in: nothing in hand, this record still agreeing, nothing found. -/
def wStart : WSt := ⟨none, true, false⟩

/-! ## What the operations compute

The store denotes a list of records, and the operations are `List.contains` and `List.insert`
on it. `Thms.find_syms` and `Thms.insert_syms` are those statements about the machine. -/

/-- The records a store holds, as the machine's scan sees them. -/
def storeRecs (rs : List (List Tok)) : List (List Tok) := rs

/-- Append-if-absent, on records. -/
def insertRec (r : List Tok) (rs : List (List Tok)) : List (List Tok) :=
  if r ∈ rs then rs else r :: rs

/-- Append-if-absent, on **edges** — the operation the saturation round performs, one candidate
at a time. -/
def insertEdge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  if e ∈ es then es else e :: es

/-- The store of an edge list: one record per edge, in the encoding the checker already
uses. -/
def edgeStore (es : List (Edge (Nat ⊕ Nat) Nat)) : List WSym :=
  storeSyms (es.map encEdge)

/-- The key of an edge. -/
def edgeKey (e : Edge (Nat ⊕ Nat) Nat) : List WSym := keySyms (encEdge e)

/-- Inserting a whole candidate list of **records**, one at a time — the machine's candidate
loop, as a function of lists. -/
def insertAllRec (cs : List (List Tok)) (rs : List (List Tok)) : List (List Tok) :=
  cs.foldl (fun acc c => insertRec c acc) rs

/-- Inserting a whole candidate list, one at a time, newest first — the machine's candidate
loop, as a function of lists. -/
def insertAll (cs : List (Edge (Nat ⊕ Nat) Nat)) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  cs.foldl (fun acc c => insertEdge c acc) es

/-! ## The bounds

Every bound is a polynomial in the **storage the operation is handed**: the store's symbol
count, the key's, and the number of records. Nothing here is uniform in the input length,
because the store is not: that is what makes the resource argument honest. -/

/-- One record, compared against the key: the lockstep, the rest of the record, and the key put
back. -/
def recCost (nr nk : Nat) : Nat := 3 * nr + 3 * nk + 5

/-- **A lookup**: one record each, then the key and the scanned store put back. -/
def findBound (S K N : Nat) : Nat := 4 * S + N * (3 * K + 5) + K + 4

/-- **An append-if-absent**: the lookup, the separator, and the key moved across twice. -/
def insertBound (S K N : Nat) : Nat := findBound S K N + (2 * K + 4)

/-- **One iteration of the candidate loop**: the key dropped, the next candidate moved onto it,
and the insert. -/
def stepBound (S W N : Nat) : Nat := insertBound S W N + (3 * W + 4)

/-- **The candidate loop**: one iteration per candidate, at the largest the store ever gets. -/
def unionBound (W N M : Nat) : Nat := M * stepBound ((N + M) * (W + 1)) W (N + M) + (W + 3)

end Silmaril.Computability.Pds.Store
