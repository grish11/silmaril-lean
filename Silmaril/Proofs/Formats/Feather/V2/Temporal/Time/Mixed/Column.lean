module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs
import Silmaril.Formats.Feather.V2.Temporal.Time.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Record
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed

open Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Arrow hiding Field Column Error
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed

private theorem companion {name : String} {ty : SchemaReader.FieldType} {f : Date64.Mixed.Field}
    (w : Date64.Mixed.Binding ⟨name, true, ty⟩ f) (i : Nat) :
    Date64.Mixed.bindField ⟨name, true, ty⟩ i = .ok f ∧
      (Field.mk name (.other ty)).layout = f.layout := by
  cases w with
  | day | millis => exact ⟨rfl, rfl⟩
  | mixed w =>
    cases w with
    | int32 | utf8 => exact ⟨rfl, rfl⟩
    | timestamp z => rcases z with rfl | rfl <;> exact ⟨rfl, rfl⟩

variable {ipc : Limits} {body : KBytes} {rows : Nat}

private theorem ticks {u : Time.TimeUnit} {xs ys : Time.Counts} {bm data : Buffer}
    (w : Time.BodyAt ipc body u xs bm data) :
    Time.readBody ipc u (Time.record xs bm data) body = .ok ys ↔ ys = xs ∧ Time.Valid u xs := by
  rw [Silmaril.Formats.Feather.V2.Temporal.Time.body_iff]
  constructor
  · rintro ⟨b, d, descs, h, valid⟩
    simp [Time.record] at descs
    have slots := w.slots
    rw [descs.1, descs.2.2.1, descs.2.2.2] at slots
    have eq := unique_slots h.slots slots
    exact ⟨eq, eq ▸ valid⟩
  · rintro ⟨rfl, valid⟩
    exact ⟨_, _, rfl, w, valid⟩

public theorem column_iff {g : MixedFlat.Group rows} {f : Field} {x : Raw}
    (w : Physical body g f x) (layout : g.field = f.layout)
    (ordered : BuffersFit body.len 0 g.buffers)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : 0 < ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (c : Column) :
    readColumn ipc body i f g = .ok c ↔ Observes x c := by
  cases w with
  | @time name u xs bm data pair node bits words slots =>
    have len : xs.length = rows := by simpa [node] using g.rowsExact
    have eq : (⟨rows, [g.node], g.buffers⟩ : RecordBatch) = Time.record xs bm data := by
      simp [Time.record, node, pair, len]
    have wire : Time.BodyAt ipc body u xs bm data :=
      ⟨len.le.trans cap, wf, align, size, pair ▸ ordered, bits, words, slots⟩
    rw [readColumn, eq, Date64.Mixed.bind_iff]
    simp only [Date64.Mixed.mapped, ticks wire, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, ⟨rfl, valid⟩, rfl⟩; exact .time valid
    · intro h; cases h with | time valid => exact ⟨_, ⟨rfl, valid⟩, rfl⟩
  | other binding w =>
    obtain ⟨bound, same⟩ := companion binding i
    simp only [readColumn, bound]
    simp only [Date64.Mixed.bind_iff, Date64.Mixed.mapped, Except.ok.injEq, exists_eq_left',
      Date64.Mixed.column_iff w (layout.trans same) ordered wf align size width cap, pure, Except.pure]
    constructor
    · rintro ⟨_, obs, rfl⟩; exact .other obs
    · intro h; cases h with | other obs => exact ⟨_, obs, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed
