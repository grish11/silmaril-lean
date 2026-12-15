module

public import Silmaril.Formats.Feather.V2.Recursive.Batch.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

/-! Independent evidence for one signed recursive IPC V5 record.
Physical columns retain the entire storage of each occurrence. Logical
slots use the separate, positional Arrow Rows.ProjectionWire relation. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Recursive.Rows

open Arrow.RecursiveSchema.Batch (Semantics.Presence)

/-- [Arrow bitmap order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L307-L356).
Only bits within the node length contribute to its own null count. -/
def Bits (s : KBytes) (n : Nat) (bits : List Bool) : Prop :=
  List.Forall₂ (fun i valid =>
    if s.len = 0 then valid = true
    else (s.get? (i / 8)).map (fun byte => byte.toNat.testBit (i % 8)) = some valid)
    (List.range n) bits

/-- This native check applies to slots reached through all ancestors. -/
def Required (nullable : Bool) (p : Semantics.Presence) : Prop :=
  nullable = false → ∀ i < p.valid.size, p.visible[i]? = some true → p.valid[i]? = some true

/-- The first record on the same original carrier as the leading schema.
Record framing and layout are separate from interpretation of the bits. -/
structure Source (limits : Arrow.RecursiveSchema.Batch.Limits) (input : KBytes) where
  schema : Arrow.RecursiveSchema.Schema
  schemaSize : Nat
  depth : Nat
  used : Nat
  leading : Schema.FrameAt limits.schema.ipc input schemaSize schema depth used
  depthBound : depth ≤ limits.schema.depth
  fieldBound : used ≤ limits.schema.ipc.fields
  arity : Schema.Arity schema.fields
  size : Nat
  record : Arrow.RecordBatch
  len : Nat
  frame : Batch.FrameAt limits.schema.ipc input (8 + schemaSize) size record len
  layouts : List Arrow.RecursiveSchema.Batch.FieldLayout
  stop : Arrow.RecursiveSchema.Batch.Cursor
  complete : Batch.Complete record (Batch.bodySlice input (8 + schemaSize) size len)
    limits schema layouts stop

variable {limits : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}

def Source.body (w : Source limits input) : KBytes :=
  Batch.bodySlice input (8 + w.schemaSize) w.size w.len

/-- Reuse the native independent slot relation. Its atoms are validity
bits, signed word partitions and adjacent offset words. No semantic
decoder or row projection equation occurs here. -/
def Source.Physical (w : Source limits input) (p : Arrow.RecursiveSchema.Batch.Semantics.Observation) : Prop :=
  p.rowCount = w.record.rowCount ∧
  Arrow.RecursiveSchema.Batch.Semantics.ColumnsWire w.body (Array.replicate w.record.rowCount true)
    w.schema.fields w.layouts p.columns

/-- Retain the original frame and the physical charge in the native result. -/
def Source.Matches (w : Source limits input) (f : Arrow.RecursiveSchema.Batch.First limits input) : Prop :=
  f.schema = w.schema ∧ f.offset = 8 + w.schemaSize ∧ f.batch.header = Batch.header w.frame.metadata ∧
  f.batch.body = w.body ∧ f.batch.layout.fields.layouts = w.layouts ∧
  f.batch.layout.fields.next = w.stop ∧ f.batch.next = 8 + w.schemaSize + 8 + w.size + w.len

end Silmaril.Formats.Feather.V2.Recursive.Rows
