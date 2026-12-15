module

public import Silmaril.Formats.Feather.V2.Recursive.Rows.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Presence
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Columns
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Projection
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Frame

/-! Physical and logical readback for the signed Int32/Int64, List and
Struct profile. The [List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L558)
permits hidden spans. [Struct validity](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L841-L852)
is independent of child validity. Exact leaf lengths, normalized List
endpoints and the physical slot budget describe the native reader. -/

public section

namespace Silmaril.Formats.Feather.V2.Recursive.Rows

section

open Arrow (FieldNode Buffer)
open Arrow.Body (sliceBuffer validAt)
open Arrow.RecursiveSchema.Batch.Semantics

variable {body : KBytes} {n : FieldNode} {b : Buffer} {nullable : Bool}
  {vis : Array Bool} {p : Presence}

/-- Physical validity includes invisible slots. Requiredness tests only reached slots. -/
theorem presence_iff :
    PresenceWire body n b nullable vis p ↔
      p.visible = vis ∧ vis.size = n.length ∧ Bits (sliceBuffer body b) n.length p.valid.toList ∧
      p.valid.toList.countP (!·) = n.nullCount ∧ Required nullable p :=
  Proofs.Formats.Feather.V2.Recursive.Rows.presence_iff

/-- Given the original bits and visibility length, count mismatch precedes
any visible required-null error. -/
theorem presence_result (i : Nat) (sz : vis.size = n.length)
    {xs : List Bool} (hb : Bits (sliceBuffer body b) n.length xs) :
    readPresence body i n b nullable vis =
      if xs.countP (!·) ≠ n.nullCount then .error (.nullCount i n.nullCount (xs.countP (!·)))
      else match requiredNull nullable ⟨vis, xs.toArray⟩ with
        | some j => .error (.requiredNull i j)
        | none => .ok ⟨vis, xs.toArray⟩ :=
  Proofs.Formats.Feather.V2.Recursive.Rows.presence_result i sz hb

/-- A Struct child inherits the conjunction of ancestor reachability and local validity. -/
theorem struct_visible (i : Nat) :
    (childVisibility p .struct)[i]? = some true ↔
      p.visible[i]? = some true ∧ p.valid[i]? = some true :=
  Proofs.Formats.Feather.V2.Recursive.Rows.struct_visible i

/-- Every slot of a normalized List window inherits the same conjunction.
A hidden window may be nonempty. -/
theorem list_visible {xs : Array Nat} {i j : Nat}
    (initial : xs[0]?.getD 0 = 0)
    (ordered : ∀ t < p.present.size, xs[t]?.getD 0 ≤ xs[t + 1]?.getD 0)
    (parent : i < p.present.size) (lo : xs[i]?.getD 0 ≤ j) (hi : j < xs[i + 1]?.getD 0) :
    (childVisibility p (.list xs))[j]? = some true ↔
      p.visible[i]? = some true ∧ p.valid[i]? = some true :=
  Proofs.Formats.Feather.V2.Recursive.Rows.list_visible initial ordered parent lo hi

end

section

open Arrow.RecursiveSchema (Field Wire.Kind)
open Arrow.RecursiveSchema.Batch (FieldLayout Cursor)
open Arrow.RecursiveSchema.Batch.Semantics
open Arrow.Body (sliceBuffer offsetAt)

variable {body : KBytes} {length : Nat}

/-- Build the independent List payload from all its original signed LE32 offsets. -/
theorem list_at {b : Arrow.Buffer} {xs : Array Nat}
    (h : List.Forall₂ (fun i n => (sliceBuffer body b).readLE (4 * i) 4 = some n ∧ n < 2^31)
      (List.range (length + 1)) xs.toList) :
    PayloadWire body length .list (some b) (.list xs) :=
  Proofs.Formats.Feather.V2.Recursive.Rows.list_at h

/-- Derive the exact payload from raw offsets or a complete partition into
signed little-endian words, including values at masked slots. -/
theorem payload_eq (i : Nat) {k : Wire.Kind} {b : Option Arrow.Buffer} {p : Payload}
    (h : PayloadWire body length k b p) :
    readPayload body i length k b = .ok p :=
  Proofs.Formats.Feather.V2.Recursive.Rows.payload_eq i h

/-- Replay an arbitrary owned subforest. The next node index is the physical
cursor even when some columns contain no visible values. -/
theorem columns_eq {r : Arrow.RecordBatch} {cap depth rows : Nat}
    {fs : List Field} {ls : List FieldLayout} {start stop : Cursor}
    (tree : Feather.V2.Recursive.Batch.Forest r body cap depth rows fs start ls stop)
    {vis : Array Bool} {cs : List Column} (h : ColumnsWire body vis fs ls cs) :
    decodeColumns (decodeColumn body depth vis) start.nodeIndex fs ls = .ok (cs, stop.nodeIndex) :=
  Proofs.Formats.Feather.V2.Recursive.Rows.columns_eq tree h

end

section

open Arrow.RecursiveSchema.Batch
open Arrow.RecursiveSchema.Batch.Rows

/-- Positional slot evidence determines at most one logical row observation. -/
theorem projection_unique {p : Semantics.Observation} {x y : Observation}
    (h : ProjectionWire p x) (g : ProjectionWire p y) : x = y :=
  Proofs.Formats.Feather.V2.Recursive.Rows.projection_unique h g

/-- On a bound physical observation, positional evidence is also sufficient. -/
theorem project_iff {limits : Limits} {schema : Arrow.RecursiveSchema.Schema}
    {input : KBytes} {off : Nat} {f : Frame limits schema input off}
    {p : Semantics.Observation} (h : Semantics.ObservationWire f p) (out : Observation) :
    project limits.schema.depth p = .ok out ↔ ProjectionWire p out :=
  Proofs.Formats.Feather.V2.Recursive.Rows.project_iff h out

end

section

open Arrow.RecursiveSchema.Batch

variable {limits : Limits} {input : KBytes}

/-- Recover the exact native schema, first frame, layout and charged cursor. -/
theorem structural (w : Source limits input) :
    ∃ f, readFirst limits input = .ok f ∧ w.Matches f :=
  Proofs.Formats.Feather.V2.Recursive.Rows.structural w

/-- With structural evidence fixed, characterize semantic admission exactly. -/
theorem physical_iff (w : Source limits input) (p : Semantics.Observation) :
    (∃ f, Semantics.readFirst limits input = .ok (f, p)) ↔ w.Physical p :=
  Proofs.Formats.Feather.V2.Recursive.Rows.physical_iff w p

/-- Independent physical evidence suffices for typed logical readback.
The same native frame is returned by both readers. -/
theorem first_eq (w : Source limits input) {p : Semantics.Observation} (h : w.Physical p) :
    ∃ f out, w.Matches f ∧ Semantics.readFirst limits input = .ok (f, p) ∧
      Rows.readFirst limits input = .ok (f, out) ∧ Rows.ProjectionWire p out ∧
      Rows.ObservationWire f.batch out :=
  Proofs.Formats.Feather.V2.Recursive.Rows.first_eq w h

/-- Identify the exact ordered rows using independent slot evidence.
Every row fits the original declarations by position. -/
theorem exact_rows (w : Source limits input) {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (rows : Rows.ProjectionWire p out) :
    ∃ f, w.Matches f ∧ Semantics.readFirst limits input = .ok (f, p) ∧
      Rows.readFirst limits input = .ok (f, out) ∧ out.rows.length = w.record.rowCount ∧
      ∀ row ∈ out.rows, Rows.RowFits w.schema.fields row :=
  Proofs.Formats.Feather.V2.Recursive.Rows.exact_rows w h rows

/-- Both directions retain the independent leading schema and original record. -/
theorem rows_iff (w : Source limits input) (out : Rows.Observation) :
    (∃ f, Rows.readFirst limits input = .ok (f, out)) ↔
      ∃ p, w.Physical p ∧ Rows.ProjectionWire p out :=
  Proofs.Formats.Feather.V2.Recursive.Rows.rows_iff w out

/-- After structural admission, lack of physical evidence is exactly a
semantic error propagated to the row reader as a source error. -/
theorem refused_iff (w : Source limits input) :
    (∃ e, Semantics.readFirst limits input = .error e ∧
      Rows.readFirst limits input = .error (.source e)) ↔ ¬ ∃ p, w.Physical p :=
  Proofs.Formats.Feather.V2.Recursive.Rows.refused_iff w

end

end Silmaril.Formats.Feather.V2.Recursive.Rows
