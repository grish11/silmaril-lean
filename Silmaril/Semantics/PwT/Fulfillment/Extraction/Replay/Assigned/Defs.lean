module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Defs

/-! # Literal register assignment before the coalesced conditional

The Leaky Semicolon, artifact draft, Fig. 1 ASSIGN and SEQ, Lemma 7.2.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned

def program (a : DraftRead) (v : Value) : Stmt :=
  .seq (.assign a.r (.val v)) (Replay.program a (.reg a.r))

/-- Fig. 1, line 492. M3a requires false everywhere on this empty carrier. -/
def assignment (a : DraftRead) (v : Value) : Model :=
  { Model.init with pre := fun _ => .ff, transform := fun _ => Formula.substReg a.r (.val v) }

/-- Candidate for sequencing the assignment before B. S4 substitutes
in the *result* of B's transformer, including for arbitrary postconditions. -/
def prepend (a : DraftRead) (v : Value) (B : Model) : Model :=
  { B with
    pre := fun n => (B.pre n).substReg a.r (.val v)
    transform := fun D p => (B.transform D p).substReg a.r (.val v)
    termination := B.termination.substReg a.r (.val v) }

def branch (a : DraftRead) (α : ThreadId) (v : Value) (d e : Event) : Model :=
  prepend a v (Replay.branch a α (.reg a.r) d e)

def extended (a : DraftRead) (α : ThreadId) (v : Value) : Model :=
  prepend a v (Replay.extended a α (.reg a.r))

def selected (v : Value) : Event := if v = 0 then 2 else 1

/-- The ASSIGN operand is fixed by line 492. S1–S6 entail S3 even off
support for this operand. The right operand must itself be derived from IF and WRITE. -/
inductive Derives (a : DraftRead) (α : ThreadId) : Stmt → Event → Event → Model → Prop where
  | seq {v d e P B} (valid : v ∈ a.values)
      (suffix : Replay.Derives a α (Replay.program a (.reg a.r)) d e B)
      (rules : a.SeqOn P (assignment a v) B) :
      Derives a α (program a v) d e P

/-- Lemma 7.2, lines 901–913. The empty ASSIGN adds no names, po pairs
or overlaps. The two IF leaves retain the choices from the suffix replay. -/
structure Witness (a : DraftRead) (α : ThreadId) (v : Value)
    (F : Presentation a (extended a α v)) : Prop where
  merged : Derives a α (program a v) 0 0 (branch a α v 0 0)
  replayed : Derives a α (program a v) 1 2 (branch a α v 1 2)
  originalComplete : a.CompleteOn (branch a α v 0 0)
  fresh : ∀ n ∈ (branch a α v 1 2).events, n ∉ (branch a α v 0 0).events
  union : Union (extended a α v) (branch a α v 0 0) (branch a α v 1 2)
  labels : LabelUnion (extended a α v) (branch a α v 0 0) (branch a α v 1 2)
  pre : ∀ n, (extended a α v).pre n = if n ∈ (branch a α v 0 0).events
    then (branch a α v 0 0).pre n else (branch a α v 1 2).pre n
  transform : ∀ D D' p, (extended a α v).transform D p = (branch a α v 0 0).transform D' p
  termination : (extended a α v).termination = (branch a α v 0 0).termination
  dep : ∀ d e, (extended a α v).dep d e ↔ (branch a α v 0 0).dep (F.merge d) (F.merge e)
  poUnion : ∀ d e, F.po d e ↔ (a.initWrite α 1 1).dep d e ∨ (a.initWrite α 2 1).dep d e
  po : ∀ d e, F.po d e ↔ (branch a α v 1 2).dep d e
  origin : ∀ n ∈ (extended a α v).events, F.merge n = 0
  complete : F.Complete
  pullback : F.Pullback
  threadLocal : F.ThreadLocal
  compound : F.Compound 0

end Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned
