module

public import Silmaril.Formats.Feather.V2.Recursive.File.Defs

/-! Opt-in ordered traversal of the signed recursive IPC file profile. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Recursive.File.Traversal

open Arrow (FileBlock)
open Arrow.RecursiveSchema (Schema)
open Arrow.RecursiveSchema.Batch (Limits)

/-- Whole-file allowances and committed usage. All three are separate
from the index count limit and the native per-frame limits. -/
structure Counts where
  records : Nat := 0
  rows : Nat := 0
  slots : Nat := 0
  deriving DecidableEq, Repr

def Counts.push (u : Counts) (x : Selected) : Counts :=
  ⟨u.records + 1, u.rows + x.observation.rowCount, u.slots + x.slots⟩

structure Observed where
  schema : Schema
  batches : List Selected
  used : Counts
  deriving Repr

inductive Cause where
  | records
  | source (error : File.Error)
  | rows
  | slots
  deriving DecidableEq, Repr

inductive Failure where
  | index (error : File.Error)
  /-- The failing zero-based ordinal is completed.used.records. -/
  | stopped (completed : Observed) (block : FileBlock) (cause : Cause)
  deriving Repr

structure State where
  used : Counts := {}
  reversed : List Selected := []

def State.result (s : State) (schema : Schema) : Observed :=
  ⟨schema, s.reversed.reverse, s.used⟩

def State.push (s : State) (x : Selected) : State :=
  ⟨s.used.push x, x :: s.reversed⟩

/-- Record allowance precedes candidate access. The native reader checks
both extents, layout and semantics with fixed fresh limits. Cumulative
rows, then slots, are checked after decoding and before commit. -/
def step (limits : Limits) (cap : Counts) (schema : Schema) (input : KBytes)
    (used : Counts) (b : FileBlock) : Except Cause Selected :=
  if used.records ≥ cap.records then .error .records
  else match readBlock limits schema input b with
    | .error e => .error (.source e)
    | .ok x =>
      if used.rows + x.observation.rowCount > cap.rows then .error .rows
      else if used.slots + x.slots > cap.slots then .error .slots
      else .ok x

/-- Low-level continuation on a block list. It does not check the index,
the starting state or EOS. Use read to validate the entire index first. -/
def walk (limits : Limits) (cap : Counts) (schema : Schema) (input : KBytes) :
    State → List FileBlock → Except Failure Observed
  | s, [] => .ok (s.result schema)
  | s, b :: bs =>
    match step limits cap schema input s.used b with
    | .error cause => .error (.stopped (s.result schema) b cause)
    | .ok x => walk limits cap schema input (s.push x) bs

/-- Check the original index and pre-footer EOS once, then visit the
blocks in order. A zero-row record consumes one record allowance. -/
def read (limits : Limits) (cap : Counts) (input : KBytes) : Except Failure Observed :=
  match readIndex limits.schema input with
  | .error e => .error (.index e)
  | .ok ix => walk limits cap ix.schema input {} ix.blocks

end Silmaril.Formats.Feather.V2.Recursive.File.Traversal
