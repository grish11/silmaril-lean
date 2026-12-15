module

public import Silmaril.Formats.Feather.V2.Recursive.Schema.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Placement.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema.Header
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema.Traversal

/-! Signed recursive IPC schema readback. Geometry fixes the original
tables and vectors independently of the parsers. All converses below
are conditional on that evidence. Placement is schema-only. -/

public section

namespace Silmaril.Formats.Feather.V2.Recursive.Schema

open Arrow.RecursiveSchema V1.FlatBuffers
open V1 (FBTable)

variable {s : KBytes} {t p : FBTable} {i depth used : Nat} {fs : List Field}
  {limits : Limits} {schema : Schema} {input : KBytes} {size : Nat}

/-- Recover the original target from a single offset word. -/
theorem offset_eq {pos : Nat} (w : UOffset s i pos) :
    Wire.fieldOffset s i = .ok pos :=
  Proofs.Formats.Feather.V2.Recursive.Schema.offset_eq w

/-- Read the local Field without normalizing an absent name to an empty string. -/
theorem header_eq {h : Wire.FieldHeader} (wf : s.wf = true) (w : HeaderAt s t p h) :
    Wire.fieldHeader s t.start = .ok h :=
  Proofs.Formats.Feather.V2.Recursive.Schema.header_eq wf w

/-- With both counters positive, reject bad arity before following any child. -/
theorem arity_error {h : Wire.FieldHeader} (wf : s.wf = true) (w : HeaderAt s t p h)
    (bad : validArity h.kind h.childrenCount = false) (depth budget : Nat) :
    readFieldAt s (depth + 1) t.start (budget + 1) =
      .error (.arity t.start h.kind h.childrenCount) :=
  Proofs.Formats.Feather.V2.Recursive.Schema.arity_error wf w bad depth budget

/-- The original V5 Message selects this ordered Schema field vector. -/
theorem root_eq {ipc : Arrow.Limits}
    (msg : Temporal.Metadata.MessageAt ipc s 1 0)
    (w : SchemaAt s msg.payload schema depth used) :
    Wire.rootFields ipc s = .ok (w.first, schema.fields.length) :=
  Proofs.Formats.Feather.V2.Recursive.Schema.root_eq msg w

/-- The native recursive witness has exactly these fields and this occurrence count.
The depth limit applies to each path independently of its siblings. -/
theorem fields_iff (wf : s.wf = true) (w : FieldsAt s i fs depth used)
    (d : Nat) (xs : List Field) (n : Nat) :
    FieldsWire s d i fs.length xs n ↔ xs = fs ∧ n = used ∧ depth ≤ d ∧ Arity fs :=
  Proofs.Formats.Feather.V2.Recursive.Schema.fields_iff wf w d xs n

/-- Characterize native schema admission from the independent original metadata. -/
theorem message_iff (w : MessageAt limits.ipc s schema depth used) (out : Schema) :
    readMessage limits s = .ok out ↔ out = schema ∧ depth ≤ limits.depth ∧
      used ≤ limits.ipc.fields ∧ Arity schema.fields :=
  Proofs.Formats.Feather.V2.Recursive.Schema.message_iff w out

/-- Bind the entire padded metadata region to the original carrier. -/
theorem frame_slice (w : FrameAt limits.ipc input size schema depth used) :
    (input.slice 8 size).toList = (input.toList.drop 8).take size :=
  Proofs.Formats.Feather.V2.Recursive.Schema.frame_slice w

/-- All accepted results have the exact tree and cursor. No later message is required. -/
theorem frame_iff (w : FrameAt limits.ipc input size schema depth used)
    (out : Schema) (next : Nat) :
    readFrame limits input = .ok (out, next) ↔ out = schema ∧ next = 8 + size ∧
      depth ≤ limits.depth ∧ used ≤ limits.ipc.fields ∧ Arity schema.fields :=
  Proofs.Formats.Feather.V2.Recursive.Schema.frame_iff w out next

/-- For this independently framed tree the only remaining checks are path depth,
total occurrences and per-kind arity. This does not classify arbitrary malformed bytes. -/
theorem frame_refused (w : FrameAt limits.ipc input size schema depth used) :
    (∃ e, readFrame limits input = .error e) ↔
      limits.depth < depth ∨ limits.ipc.fields < used ∨ ¬ Arity schema.fields :=
  Proofs.Formats.Feather.V2.Recursive.Schema.frame_refused w

/-- The existing schema-only plan retains every ordered declaration and assigns
one node per occurrence. This makes no assertion about RecordBatch storage. -/
theorem placement (w : FrameAt limits.ipc input size schema depth used)
    (d : depth ≤ limits.depth) (u : used ≤ limits.ipc.fields) (ok : Arity schema.fields) :
    ∃ plan, Batch.Placement.read limits input = .ok (schema, 8 + size, plan) ∧
      plan.next.node = used ∧ plan.next.buffer ≤ 2 * used ∧
      plan.fields.map Batch.Placement.FieldPlan.declaration = schema.fields :=
  Proofs.Formats.Feather.V2.Recursive.Schema.placement w d u ok

end Silmaril.Formats.Feather.V2.Recursive.Schema
