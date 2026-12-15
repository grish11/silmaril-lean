module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Defs

/-! Physical membership includes the words at masked slots. Whole-day
validity is a separate property of the present DATE64 milliseconds. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed

open Arrow

inductive Binding : SchemaReader.Field → Field → Prop where
  | mixed {f g} : FieldWire f g → Binding f (.mixed g)
  | day {name} : Binding ⟨name, true, .date .day⟩ (.date name .day)
  | millis {name} : Binding ⟨name, true, .date .millisecond⟩ (.date name .millisecond)

inductive Raw where
  | mixed (column : MixedFlat.Timestamp.Column)
  | days (values : List (Option Int32))
  | millis (values : Millis)

inductive Physical (body : KBytes) {rows : Nat} (g : MixedFlat.Group rows) : Field → Raw → Prop where
  | mixed {f c} : ColumnWire body f g c → Physical body g (.mixed f) (.mixed c)
  | days {name xs} : ColumnWire body ⟨name, true, .int32⟩ g (.int32 xs) →
      Physical body g (.date name .day) (.days xs)
  | millis {name xs bitmap data} :
      g.buffers = [bitmap, data] → g.node = ⟨xs.length, xs.countP Option.isNone⟩ →
      (bitmap.length = 0 ∨ xs.length ≤ 8 * bitmap.length) → 8 * xs.length ≤ data.length →
      List.Forall₂ (Slot (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data))
        (List.range xs.length) xs →
      Physical body g (.date name .millisecond) (.millis xs)

inductive PhysicalColumns (body : KBytes) {rows : Nat} :
    List Field → List (MixedFlat.Group rows) → List Raw → Prop where
  | nil : PhysicalColumns body [] [] []
  | cons {f fs g gs x xs} : Physical body g f x → PhysicalColumns body fs gs xs →
      PhysicalColumns body (f :: fs) (g :: gs) (x :: xs)

/-- Original, delimited bytes. The same assignment covers every node and
descriptor, with the original column order and full body offsets. -/
structure RecordAt (ipc : Limits) (sch msg body : KBytes) where
  schema : SchemaReader.Schema
  header : Metadata.Date64.Mixed.SchemaMessage ipc sch schema
  fields : List Field
  binding : List.Forall₂ Binding schema.fields fields
  batch : RecordBatch
  metadata : Metadata.BatchAt ipc msg batch body.len
  source : body.wf = true
  aligned : body.len % 8 = 0
  size : body.len ≤ ipc.bodyBytes
  ordered : BuffersFit body.len 0 batch.buffers
  assignment : MixedFlat.Assignment batch.rowCount (fields.map Field.layout) batch.nodes [] batch.buffers
  values : List Raw
  columns : PhysicalColumns body fields assignment.groups values

inductive Observes : Raw → Column → Prop where
  | mixed {c} : Observes (.mixed c) (.mixed c)
  | days {xs} : Observes (.days xs) (.date .day (xs.map (Option.map DateInterop.Date32.toCivil)))
  | millis {xs ds} : List.Forall₂ CivilSlot xs ds → Observes (.millis xs) (.date .millisecond ds)

def Aligned (values : List Raw) : Prop :=
  ∀ xs, Raw.millis xs ∈ values → WholeDays xs

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed
