module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Columns
import all Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Agreement

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay

open Silmaril.Formats Silmaril.Formats.Feather Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal (Slot Piece logical rowCount)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
open Arrow.MixedFlat.Timestamp (Field Batch Stream)
open V1.Physical (PhysicalColumn)

variable {limits : Arrow.ObservationLimits} {input : KBytes}
  {schema : Arrow.SchemaReader.Schema} {storage : Stream}

-- Recover signed words and the exact height of each piece before
-- concatenating any batches. The column law also applies after expansion.
private theorem piece {b : Batch} {body : KBytes} {groups : List (Arrow.MixedFlat.Group b.rowCount)}
    (wire : V2.Temporal.ColumnsWire body storage.fields groups b.columns)
    (i : Nat) (hi : i < storage.fields.length) :
    ∃ xs, Piece (storage.fields[i]'hi).kind i b xs := by
  have shape := V2.Temporal.columns_shape wire
  have typed := typed_columns wire
  have hc : i < b.columns.length := shape.length_eq ▸ hi
  obtain ⟨xs, val⟩ := typed.get hi hc
  have size := shape.get hi hc
  erw [val] at size
  have length (f : Field) (ys : List (Option (Slot f.kind))) (n : Nat)
      (h : V2.Temporal.ColumnShape n f (logical f.kind ys)) : ys.length = n := by
    rcases f with ⟨name, nullable, kind⟩
    cases kind with
    | int32 | utf8 => exact h
    | timestamp _ => exact (List.length_map ..).symm.trans h
  exact ⟨xs, (List.getElem?_eq_getElem hc).trans (congrArg some val), length _ _ _ size⟩

private theorem column {src : Arrow.SchemaReader.Field} {f : Field} {i : Nat}
    (binding : V2.Temporal.MixedDay.Storage src f) (nullable : src.nullable = true)
    {parts : List (List (Option (Slot f.kind)))}
    (pieces : List.Forall₂ (Piece f.kind i) storage.batches parts) :
    ∃ c, ColumnAt storage.batches i src c := by
  have flag := (V2.Temporal.MixedDay.labels binding).2.symm.trans nullable
  cases binding with
  | mixed h => exact ⟨_, .mixed h ⟨supported h flag, parts, pieces, rfl⟩⟩
  | day => exact ⟨_, .day parts pieces⟩

public theorem representable_columns
    (binding : List.Forall₂ V2.Temporal.MixedDay.Storage schema.fields storage.fields)
    (records : ∀ b ∈ storage.batches, ∃ (body : KBytes) (groups : List (Arrow.MixedFlat.Group b.rowCount)),
      V2.Temporal.ColumnsWire body storage.fields groups b.columns) :
    (∃! obs, Represents schema storage obs) ↔ ∀ f ∈ schema.fields, f.nullable = true := by
  constructor
  · rintro ⟨_, rep, _⟩
    exact all_nullable rep
  · intro nullable
    have all : ∃ cs, Columns schema storage cs := by
      obtain ⟨cs, cols⟩ := collect (R := fun p c => ColumnAt storage.batches p.2 p.1 c)
        schema.fields.zipIdx (by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          rw [List.getElem_zipIdx, Nat.zero_add]
          have hf : i < schema.fields.length := by simpa using hi
          have hs := binding.length_eq ▸ hf
          obtain ⟨parts, h⟩ := collect (R := Piece storage.fields[i].kind i) storage.batches (by
            intro b mem
            obtain ⟨_, _, wire⟩ := records b mem
            exact piece wire i hs)
          exact column (binding.get hf hs) (nullable _ (List.get_mem ..)) h)
      exact ⟨cs, binding, cols⟩
    obtain ⟨cs, cols⟩ := all
    let obs := Ordered.ofColumns (rowCount storage) cs (aligned cols)
    have rep : Represents schema storage obs := ⟨cs, cols, _, rfl⟩
    exact ⟨obs, rep, fun _ h => represents_unique h rep⟩

public theorem representable (w : V2.Temporal.MixedDay.FileAt limits input schema storage) :
    (∃! obs, Represents schema storage obs) ↔ ∀ f ∈ schema.fields, f.nullable = true := by
  apply representable_columns w.fields
  intro b mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨r⟩ := w.records.get (w.records.length_eq.symm ▸ hj) hj
  erw [r.rows]
  exact ⟨_, _, r.columns⟩

public theorem agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cs)
    (v2 : V2.Temporal.MixedDay.FileAt limits input schema storage)
    (nullable : ∀ f ∈ schema.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      V2.Temporal.Reads limits input storage.fields v2.span.start 0 (16 + v2.schemaSize)
        v2.blocks storage.batches ∧
      ∃! y, Represents schema storage y ∧
        (x = y ↔ table.numRows = rowCount storage ∧ Columns schema storage cs) := by
  obtain ⟨rel, _, _, read, _⟩ := Ordered.of_wire v1
  obtain ⟨y, rep, unique⟩ := (representable v2).mpr nullable
  refine ⟨rel, read, (V2.Temporal.MixedDay.reads v2).2.2.2.2.2, y, ⟨rep, ?_⟩, fun _ h => unique _ h.1⟩
  rw [← represents_iff (Ordered.wire_aligned v1)]
  exact ⟨fun eq => eq.symm ▸ rep, fun h => unique _ h⟩

public theorem day_column (w : V2.Temporal.MixedDay.FileAt limits input schema storage)
    {obs : Ordered.Observation} (rep : Represents schema storage obs)
    {i : Nat} {name : String} (atDay : schema.fields[i]? = some ⟨name, true, .date .day⟩) :
    ∃ parts : List Date32.Days, List.Forall₂ (Piece .int32 i) storage.batches parts ∧
      (Ordered.toColumns obs)[i]? = some (Date32.column name parts.flatten) ∧
      ∀ j (hj : j < storage.batches.length),
        let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
        ∃ (r : V2.Temporal.Metadata.RecordAt limits.ipc input storage.fields b storage.batches[j])
          (g : Arrow.MixedFlat.Group r.record.rowCount) (xs : Date32.Days),
          parts[j]? = some xs ∧ r.assignment.groups[i]? = some g ∧
          xs.countP Option.isNone = g.node.nullCount ∧
          Arrow.DateValues.decodeBatch limits.ipc .day ⟨8, 0, 0, true⟩
            ⟨r.record.rowCount, [g.node], g.buffers⟩
            (input.slice (b.offset + b.metadataLength) b.bodyLength) = .ok (Date32.civil xs) := by
  obtain ⟨hi, field⟩ := List.getElem?_eq_some_iff.mp atDay
  obtain ⟨c, pos, col⟩ := (observations rep).2.2 i hi
  rw [field] at col
  cases col with
  | mixed binding _ => cases binding
  | day parts pieces =>
    refine ⟨parts, pieces, pos, fun j hj => ?_⟩
    obtain ⟨r, all⟩ := (V2.Temporal.MixedDay.batch w j hj).2
    obtain ⟨g, xs, group, seen, _, nulls, read⟩ := all i name atDay
    have hp := pieces.length_eq ▸ hj
    have piece := (pieces.get hj hp).1
    have eq : parts[j] = xs :=
      Arrow.MixedFlat.Timestamp.Column.int32.inj (Option.some.inj (piece.symm.trans seen))
    exact ⟨r, g, xs, (List.getElem?_eq_getElem hp).trans (congrArg some eq), group, nulls, read⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
