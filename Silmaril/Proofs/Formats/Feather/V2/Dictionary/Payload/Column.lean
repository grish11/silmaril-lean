module

public import Silmaril.Formats.Feather.V2.Dictionary.Payload.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload

open Silmaril.Formats
open Arrow
open Arrow.Dictionary (BatchMessage)
open Arrow.Dictionary.Stream (DictionaryValues)
open Arrow.Dictionary.Stream.Internal (valueField readColumn)
open Silmaril.Formats.Feather.V2.Dictionary.Payload

variable {bitmap offsets data : KBytes} {i : Nat} {xs : DictionaryValues}

private theorem utf8 (bytes : ByteArray) (s : String) :
    String.fromUTF8? bytes = some s ↔ bytes = s.toByteArray := by
  constructor
  · unfold String.fromUTF8?
    split
    · intro eq
      cases Option.some.inj eq
      rfl
    · simp
  · rintro rfl
    simp [String.fromUTF8?, s.isValidUTF8]

public theorem slot_iff (wf : bitmap.wf = true) (x : Option String) :
    Body.CellWire (.utf8 bitmap offsets data) i (x.map Value.utf8) ↔ Slot bitmap offsets data i x := by
  constructor
  · rintro ⟨live, valid, lo, hi, low, high, order, bound, text⟩
    have bit := (Body.validAt_iff bitmap wf i live).mp valid
    have l := (Body.offsetAt_iff offsets i lo).mp low
    have h := (Body.offsetAt_iff offsets (i + 1) hi).mp high
    cases live <;> cases x <;> simp at text
    · exact ⟨bit, lo, hi, l, h, order, bound, by simp⟩
    · exact ⟨bit, lo, hi, l, h, order, bound, by simpa using (utf8 _ _).mp text⟩
  · rintro ⟨bit, lo, hi, l, h, order, bound, bytes⟩
    refine ⟨x.isSome, (Body.validAt_iff bitmap wf i _).mpr bit, lo, hi,
      (Body.offsetAt_iff offsets i lo).mpr l, (Body.offsetAt_iff offsets (i + 1) hi).mpr h,
      order, bound, ?_⟩
    cases x with
    | none => rfl
    | some s => exact ⟨s, (utf8 _ _).mpr (bytes s rfl), rfl⟩

private theorem cells_iff (wf : bitmap.wf = true) (is : List Nat) :
    Body.CellsWire (.utf8 bitmap offsets data) is (tagged xs) ↔
      List.Forall₂ (Slot bitmap offsets data) is xs := by
  induction is generalizing xs with
  | nil => cases xs <;> simp [Body.CellsWire, tagged]
  | cons i is ih =>
    cases xs with
    | nil => simp [Body.CellsWire, tagged]
    | cons x xs =>
      change (Body.CellWire _ i (x.map Value.utf8) ∧ Body.CellsWire _ is (tagged xs)) ↔ _
      rw [slot_iff wf, ih]
      simp

private theorem nulls (xs : DictionaryValues) :
    (tagged xs).countP Option.isNone = xs.countP Option.isNone := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [tagged]

private theorem initial :
    ((Body.offsetAt offsets 0).any fun n => decide (n ≤ data.len)) = true ↔
      ∃ n, Offset offsets 0 n ∧ n ≤ data.len := by
  simp only [Offset, ← Body.offsetAt_iff]
  cases Body.offsetAt offsets 0 <;> simp

public theorem column_iff (wf : bitmap.wf = true) (node : FieldNode) :
    Body.readColumn node (.utf8 bitmap offsets data) = .ok (tagged xs) ↔
      ColumnAt node bitmap offsets data xs := by
  rw [Body.readColumn_iff]
  simp only [Body.ColumnWire, Body.ColumnBuffers.validity, Body.PayloadExtent,
    initial, cells_iff wf, nulls]
  constructor
  · rintro ⟨bits, ⟨storage, first⟩, slots, count⟩
    exact ⟨bits, storage, first, slots, count⟩
  · intro w
    exact ⟨w.validity, ⟨w.storage, w.initial⟩, w.slots, w.nulls⟩

variable {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {start : Nat} {m : BatchMessage}

public theorem window {ipc : Arrow.Limits} (wf : input.wf = true) (w : Layout ipc input start m)
    {b : Buffer} (h : b ∈ m.metadata.buffers) :
    (w.window b).wf = true ∧ (w.window b).len = b.length ∧
      (w.window b).toList = (input.toList.drop (start + b.offset)).take b.length := by
  have body := KBytes.wf_slice input start m.bodyLength wf w.extent
  have len := KBytes.len_slice input start m.bodyLength
  have bound := (BuffersFit.mem_fits w.fits.2.2.2 h).2.2
  have bytes := KBytes.toList_slice input start m.bodyLength wf w.extent
  rw [← len] at bound
  refine ⟨KBytes.wf_slice _ _ _ body bound, KBytes.len_slice _ _ _, ?_⟩
  exact Arrow.Dictionary.File.Internal.buffer_bytes body (by rw [len]; exact bytes) bound

public theorem span {ipc : Arrow.Limits} (wf : input.wf = true) (w : Layout ipc input start m)
    (h : w.Values xs) (j : Fin xs.length) :
    let bytes := w.window w.data
    ∃ lo hi, Offset (w.window w.offsets) j.val lo ∧ Offset (w.window w.offsets) (j.val + 1) hi ∧
      lo ≤ hi ∧ hi ≤ w.data.length ∧
      (bytes.slice lo (hi - lo)).toList = (input.toList.drop (start + w.data.offset + lo)).take (hi - lo) ∧
      ∀ s, xs[j.val] = some s → (bytes.slice lo (hi - lo)).toByteArray = s.toByteArray := by
  have slot := h.slots.get (by rw [h.slots.length_eq]; exact j.isLt) j.isLt
  simp only [List.get_eq_getElem, List.getElem_range] at slot
  obtain ⟨_, lo, hi, l, r, order, bound, text⟩ := slot
  obtain ⟨good, len, original⟩ := window wf w (b := w.data) (by simp [w.buffers])
  refine ⟨lo, hi, l, r, order, len ▸ bound, ?_, text⟩
  exact Arrow.Dictionary.File.Internal.buffer_bytes (buffer := ⟨lo, hi - lo⟩)
    good (by rw [len]; exact original) (by change lo + (hi - lo) ≤ _; omega)

public theorem read_eq (w : Layout lim.ipc input start m) :
    readColumn lim input start m valueField =
      (Body.readColumn w.node w.column).mapError Arrow.Dictionary.Stream.Error.column := by
  let body := input.slice start m.bodyLength
  have read := (readBody_iff lim.ipc input start m.bodyLength body).mpr
    ⟨w.aligned, w.padded, w.cap, w.extent, rfl⟩
  have fits : m.metadata.Fits [valueField] body.len := by
    rw [show body.len = m.bodyLength from KBytes.len_slice _ _ _]
    exact w.fits
  obtain ⟨frame, check⟩ := (validateBatch_iff _ _ _).mpr fits
  have eq : frame = ⟨m.metadata, body, fits⟩ := by
    simpa [validateBatch, fits] using check.symm
  simp only [readColumn, read, check, eq, Except.mapError, bind, Except.bind, w.nodes, w.buffers]
  rfl

public theorem read_iff (wf : input.wf = true) (w : Layout lim.ipc input start m) :
    readColumn lim input start m valueField = .ok (tagged xs) ↔ w.Values xs := by
  have bit := (window wf w (b := w.bitmap) (by simp [w.buffers])).1
  rw [read_eq w, Layout.Values, ← column_iff bit]
  unfold Layout.column
  cases Body.readColumn .. <;> simp [Except.mapError]

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload
