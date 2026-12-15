module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import Silmaril.Formats.Arrow.DateValues.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Temporal.MixedDay

private theorem counts {α : Type} (f : Int32 → α) (xs : List (Option Int32)) :
    (xs.map (Option.map f)).countP Option.isNone = xs.countP Option.isNone := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all

private theorem slots {bitmap data : KBytes} {is : List Nat} {xs : List (Option Int32)}
    (node : FieldNode) (h : Body.CellsWire (.int32 bitmap data) is (xs.map (Option.map Value.int32))) :
    List.Forall₂ (DateValues.SlotWire .day ⟨0, node, bitmap, data⟩) is
      (xs.map (Option.map DateInterop.Date32.toCivil)) := by
  induction is generalizing xs with
  | nil => cases xs <;> first | exact .nil | contradiction
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨bit, valid, word, raw, value⟩, tail⟩ := h
      refine .cons ⟨bit, word, by simpa [Body.ColumnBuffers.validity] using valid,
        by simpa [DateValues.Unit.width] using raw, ?_⟩ (ih tail)
      cases bit <;> cases x <;> simp_all [DateValues.Unit.toCivil?]

variable {limits : Limits} {rows : Nat} {body : KBytes}

private theorem decode {bitmap data : Buffer} {node : FieldNode} {xs : List (Option Int32)}
    (wf : body.wf = true) (size : body.len ≤ limits.bodyBytes) (cap : rows ≤ limits.rows)
    (ordered : BuffersFit body.len 0 [bitmap, data]) (eq : node.length = rows)
    (wire : Body.ColumnWire node (.int32 (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data))
      (xs.map (Option.map Value.int32))) :
    xs.length = rows ∧ xs.countP Option.isNone = node.nullCount ∧
      DateValues.decodeBatch limits .day ⟨8, 0, 0, true⟩ ⟨rows, [node], [bitmap, data]⟩ body =
        .ok (xs.map (Option.map DateInterop.Date32.toCivil)) := by
  let v : DateValues.View := ⟨0, node, Body.sliceBuffer body bitmap, Body.sliceBuffer body data⟩
  obtain ⟨bits, words, cells, nullCount⟩ := wire
  rw [counts] at nullCount
  have days := slots node cells
  have len : xs.length = rows := by simpa [eq] using days.length_eq.symm
  refine ⟨len, nullCount, (DateValues.decodeBatch_iff ..).mpr ⟨v, ?_, ?_, days, ?_⟩⟩
  · simp [DateValues.batchView, wf, Nat.not_lt.mpr size, eq, ordered, v]
  · obtain ⟨⟨_, _, b⟩, ⟨after, _, d⟩, _⟩ := ordered
    have bv : v.validity.wf = true := KBytes.wf_slice _ _ _ wf b
    have dv : v.values.wf = true := KBytes.wf_slice _ _ _ wf d
    have bl : v.validity.len = bitmap.length := KBytes.len_slice ..
    have dl : v.values.len = data.length := KBytes.len_slice ..
    have fits : v.validity.len + v.values.len ≤ limits.bodyBytes := by omega
    have nulls : node.nullCount ≤ node.length := by rw [← nullCount, eq, ← len]; exact List.countP_le_length
    change Body.BitmapExtent v.validity node.length at bits
    change 4 * node.length ≤ v.values.len at words
    have desc : DateValues.Descriptor.validate ⟨8, 0, 0, true⟩ .day = .ok () := rfl
    simp [DateValues.check, desc, bv, dv, show v.start = 0 from rfl, show v.node = node from rfl,
      bits, DateValues.Unit.width, Nat.not_lt.mpr (eq.le.trans cap), Nat.not_lt.mpr fits,
      Nat.not_lt.mpr nulls, Nat.not_lt.mpr words, bind, Except.bind, pure, Except.pure]
  · exact (counts _ xs).trans nullCount

private theorem split_buffers {n prev : Nat} {xs ys : List Buffer}
    (h : BuffersFit n prev (xs ++ ys)) : BuffersFit n prev xs ∧ BuffersFit n 0 ys := by
  induction xs generalizing prev with
  | nil =>
    cases ys with
    | nil => exact ⟨trivial, trivial⟩
    | cons _ _ => exact ⟨trivial, ⟨Nat.zero_le _, h.1.2⟩, h.2⟩
  | cons _ _ ih =>
    obtain ⟨front, rest⟩ := ih h.2
    exact ⟨⟨h.1, front⟩, rest⟩

private theorem buffers {ds : List Buffer} {v : Body.ColumnBuffers}
    (h : Body.nextColumn body .int32 ds = some (v, [])) :
    ∃ b d, ds = [b, d] ∧ v = .int32 (Body.sliceBuffer body b) (Body.sliceBuffer body d) := by
  cases ds with
  | nil => contradiction
  | cons b tail =>
    cases tail with
    | nil => contradiction
    | cons d rest =>
      cases Option.some.inj h
      exact ⟨b, d, rfl, rfl⟩

public theorem day_at {logical : List SchemaReader.Field} {fields : List MixedFlat.Timestamp.Field}
    {groups : List (MixedFlat.Group rows)} {columns : List MixedFlat.Timestamp.Column}
    (wf : body.wf = true) (size : body.len ≤ limits.bodyBytes) (cap : rows ≤ limits.rows)
    (binding : List.Forall₂ Storage logical fields)
    (ordered : BuffersFit body.len 0 (groups.flatMap MixedFlat.Group.buffers))
    (wire : ColumnsWire body fields groups columns)
    {i : Nat} {name : String} (atDay : logical[i]? = some ⟨name, true, .date .day⟩) :
    DayRead limits body groups columns i := by
  induction wire generalizing logical i with
  | nil => cases binding; simp at atDay
  | @cons f fs g gs col cols head tail ih =>
    cases binding with
    | cons field more =>
      obtain ⟨front, rest⟩ := split_buffers (xs := g.buffers) ordered
      cases i with
      | succ i => exact ih more rest atDay
      | zero =>
        cases Option.some.inj atDay
        cases field with
        | mixed h => cases h
        | day =>
          cases col <;> try contradiction
          rename_i xs
          obtain ⟨v, view, values⟩ := head
          obtain ⟨bitmap, data, eq, rfl⟩ := buffers view
          refine ⟨g, xs, rfl, rfl, ?_⟩
          rw [eq] at front ⊢
          exact decode wf size cap front g.rowsExact values

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay
