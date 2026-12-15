module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.DateBatch.Thms
import Silmaril.Formats.Arrow.DateValues.Thms
import Silmaril.Formats.DateInterop.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Date64
open Silmaril.Numeric.Gregorian (CivilDate)
open DateInterop.Date64 (millisecondsPerDay)

private theorem slot_iff {bitmap data : KBytes} {i : Nat} {x : Option Int64} {d : Option CivilDate}
    (node : FieldNode) (raw : Slot bitmap data i x) :
    DateValues.SlotWire .millisecond ⟨0, node, bitmap, data⟩ i d ↔ CivilSlot x d := by
  obtain ⟨v, word, valid, read, rfl⟩ := raw
  simp only [DateValues.SlotWire, Nat.zero_add, DateValues.Unit.width, valid, read, Option.some.injEq]
  cases v
  · simp
    exact ⟨fun h => h.symm ▸ .null, fun h => by cases h; rfl⟩
  · simp
    constructor
    · rintro ⟨civil, val, rfl⟩
      change DateInterop.Date64.toCivil? _ = some civil at val
      unfold DateInterop.Date64.toCivil? DateInterop.Date64.toEpochDay? at val
      split at val <;> try contradiction
      cases Option.some.inj val
      exact .value _ (by assumption)
    · intro h
      cases h with
      | value _ whole =>
        refine ⟨_, ?_, rfl⟩
        simp only [DateValues.Unit.toCivil?, DateInterop.Date64.toCivil?, DateInterop.Date64.toEpochDay?,
          whole, ↓reduceIte, Option.map_some]

private theorem slots {bitmap data : KBytes} {indices : List Nat} {xs : Millis} {ds : DateValues.Column}
    (node : FieldNode) (raw : List.Forall₂ (Slot bitmap data) indices xs) :
    List.Forall₂ (DateValues.SlotWire .millisecond ⟨0, node, bitmap, data⟩) indices ds ↔
      List.Forall₂ CivilSlot xs ds := by
  induction raw generalizing ds with
  | nil => simp
  | cons first _ ih =>
    cases ds with
    | nil => simp
    | cons d ds => simp only [List.forall₂_cons, slot_iff node first, ih]

private theorem nulls {xs : Millis} {ds : DateValues.Column} (h : List.Forall₂ CivilSlot xs ds) :
    ds.countP Option.isNone = xs.countP Option.isNone := by
  induction h with
  | nil => rfl
  | cons head _ ih => cases head <;> simp [ih]

public theorem recover {xs : Millis} {ds : DateValues.Column} (h : List.Forall₂ CivilSlot xs ds) :
    ds.map (fun d => d.bind DateInterop.Date64.ofCivil?) = xs := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | null => simp [ih]
    | value x whole =>
      have val : DateInterop.Date64.toCivil? x = some (CivilDate.ofEpochDay (x.toInt / millisecondsPerDay)) := by
        simp [DateInterop.Date64.toCivil?, DateInterop.Date64.toEpochDay?, whole]
      simp [ih, DateInterop.Date64.ofCivil?_toCivil? val]

variable {limits : Limits} {sch msg body : KBytes} {name : String} {xs : Millis}

-- A single DATE64 group inside a larger indexed body uses these same
-- original bitmap and value offsets.
public theorem body_iff {bm dataBuf : Buffer}
    (wf : body.wf = true) (cap : body.len ≤ limits.bodyBytes) (rows : xs.length ≤ limits.rows)
    (ordered : BuffersFit body.len 0 [bm, dataBuf])
    (bitmapSize : bm.length = 0 ∨ xs.length ≤ 8 * bm.length) (dataSize : 8 * xs.length ≤ dataBuf.length)
    (raw : List.Forall₂ (Slot (Body.sliceBuffer body bm) (Body.sliceBuffer body dataBuf))
      (List.range xs.length) xs) (ds : DateValues.Column) :
    DateValues.decodeBatch limits .millisecond ⟨8, 1, 0, true⟩ (record xs bm dataBuf) body = .ok ds ↔
      List.Forall₂ CivilSlot xs ds := by
  let node : FieldNode := ⟨xs.length, xs.countP Option.isNone⟩
  let v : DateValues.View := ⟨0, node, Body.sliceBuffer body bm, Body.sliceBuffer body dataBuf⟩
  have view : DateValues.batchView limits (record xs bm dataBuf) body = .ok v := by
    simp [DateValues.batchView, record, wf, Nat.not_lt.mpr cap, ordered, v, node]
  have checked : DateValues.check limits .millisecond ⟨8, 1, 0, true⟩ v = .ok () := by
    obtain ⟨⟨_, _, bitmap⟩, ⟨after, _, data⟩, _⟩ := ordered
    have bv : v.validity.wf = true := KBytes.wf_slice _ _ _ wf bitmap
    have dv : v.values.wf = true := KBytes.wf_slice _ _ _ wf data
    have bl : v.validity.len = bm.length := KBytes.len_slice ..
    have dl : v.values.len = dataBuf.length := KBytes.len_slice ..
    have fits : v.validity.len + v.values.len ≤ limits.bodyBytes := by omega
    have bits : Body.BitmapExtent v.validity xs.length := by simpa [Body.BitmapExtent, bl] using bitmapSize
    have words : 8 * xs.length ≤ v.values.len := dl.symm ▸ dataSize
    have count : xs.countP Option.isNone ≤ xs.length := List.countP_le_length
    have desc : DateValues.Descriptor.validate ⟨8, 1, 0, true⟩ .millisecond = .ok () := rfl
    simp [DateValues.check, desc, bv, dv, show v.start = 0 from rfl, show v.node = node from rfl,
      node, bits, DateValues.Unit.width, Nat.not_lt.mpr rows, Nat.not_lt.mpr fits,
      Nat.not_lt.mpr count, Nat.not_lt.mpr words, bind, Except.bind, pure, Except.pure]
  rw [DateValues.decodeBatch_iff, view]
  constructor
  · rintro ⟨_, layout, _, wire⟩
    cases Except.ok.inj layout
    exact (slots node raw).mp wire.1
  · intro h
    exact ⟨v, rfl, checked, (slots node raw).mpr h, nulls h⟩

public theorem decode_iff (schema : Metadata.Date64.SchemaMessage limits sch name)
    (w : RecordAt limits msg body xs) (ds : DateValues.Column) :
    DateBatch.decode limits sch msg body = .ok ds ↔ List.Forall₂ CivilSlot xs ds := by
  rw [DateBatch.decode_iff, Metadata.Date64.read_schema schema, Metadata.read_record w.metadata,
    ← body_iff w.source w.size w.metadata.budget w.ordered w.bits w.words w.slots ds,
    DateValues.decodeBatch_iff]
  constructor
  · rintro ⟨_, _, _, _, _, v, field, batch, _, rest⟩
    cases Except.ok.inj field
    cases Except.ok.inj batch
    exact ⟨v, rest⟩
  · rintro ⟨v, rest⟩
    exact ⟨.little, name, true, .millisecond, _, v, rfl, rfl, w.aligned, rest⟩

private theorem whole_iff (values : Millis) :
    (∃ ds, List.Forall₂ CivilSlot values ds) ↔ WholeDays values := by
  constructor
  · rintro ⟨ds, h⟩
    induction h with
    | nil => simp [WholeDays]
    | cons first _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with eq | rest
      · cases eq
        cases first with
        | value _ aligned => exact aligned
      · exact ih x rest
  · intro whole
    induction values with
    | nil => exact ⟨[], .nil⟩
    | cons x rest ih =>
      obtain ⟨ds, slots⟩ := ih (fun v h => whole v (List.mem_cons_of_mem _ h))
      cases x with
      | none => exact ⟨_, .cons .null slots⟩
      | some v => exact ⟨_, .cons (.value v (whole v List.mem_cons_self)) slots⟩

public theorem accepted_iff (schema : Metadata.Date64.SchemaMessage limits sch name)
    (w : RecordAt limits msg body xs) :
    (∃ ds, DateBatch.decode limits sch msg body = .ok ds) ↔ WholeDays xs := by
  simp only [decode_iff schema w]
  exact whole_iff xs

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64
