module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Defs

/-! Independent little-endian Schema, uncompressed RecordBatch and
column witnesses. The assignment covers the original node and buffer
vectors. Physical membership permits invalid present Time or DATE64
words so that their semantic checks remain separate. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time.Mixed

open Arrow

inductive FieldAt (s : KBytes) (pos : Nat) : Field → Prop where
  | time {name u} : Time.FieldAt s pos ⟨name, u⟩ → FieldAt s pos ⟨name, .time u⟩
  | other {name ty} : Metadata.Date64.Mixed.FieldAt s pos ⟨name, true, ty⟩ →
      FieldAt s pos ⟨name, .other ty⟩

structure SchemaAt (ipc : Limits) (s : KBytes) (t : V1.FBTable) (fs : List Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : V1.FlatBuffers.ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first fs.length
  budget : fs.length ≤ ipc.fields
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  fields : List.Forall₂ (fun i f => FieldAt s (first + 4 * i) f) (List.range fs.length) fs

def SchemaMessage (ipc : Limits) (s : KBytes) (fs : List Field) : Prop :=
  ∃ msg : Metadata.MessageAt ipc s 1 0, Nonempty (SchemaAt ipc s msg.payload fs)

inductive Raw where
  | time (unit : TimeUnit) (ticks : Counts)
  | other (column : Date64.Mixed.Raw)

inductive Physical (body : KBytes) {rows : Nat} (g : MixedFlat.Group rows) : Field → Raw → Prop where
  | time {name u xs bm data} :
      g.buffers = [bm, data] → g.node = ⟨xs.length, xs.countP Option.isNone⟩ →
      (bm.length = 0 ∨ xs.length ≤ 8 * bm.length) → byteWidth u * xs.length ≤ data.length →
      List.Forall₂ (Time.Slot u (Body.sliceBuffer body bm) (Body.sliceBuffer body data))
        (List.range xs.length) xs →
      Physical body g ⟨name, .time u⟩ (.time u xs)
  | other {name ty f x} : Date64.Mixed.Binding ⟨name, true, ty⟩ f →
      Date64.Mixed.Physical body g f x → Physical body g ⟨name, .other ty⟩ (.other x)

/-- No schema parse, layout assignment or column read is a premise. -/
structure RecordAt (ipc : Limits) (sch msg body : KBytes) where
  fields : List Field
  header : SchemaMessage ipc sch fields
  batch : RecordBatch
  metadata : Metadata.BatchAt ipc msg batch body.len
  source : body.wf = true
  aligned : body.len % 8 = 0
  size : body.len ≤ ipc.bodyBytes
  ordered : BuffersFit body.len 0 batch.buffers
  assignment : MixedFlat.Assignment batch.rowCount (fields.map Field.layout) batch.nodes [] batch.buffers
  values : List Raw
  columns : List.Forall₂ (fun p x => Physical body p.2 p.1 x) (fields.zip assignment.groups) values

inductive Observes : Raw → Column → Prop where
  | time {u xs} : Time.Valid u xs → Observes (.time u xs) (.time u xs)
  | other {x c} : Date64.Mixed.Observes x c → Observes (.other x) (.other c)

/-- TIME checks the half-open day range. DATE64 checks divisibility
by a whole day. Both restrict present slots only. -/
def Valid : Raw → Prop
  | .time u xs => Time.Valid u xs
  | .other (.millis xs) => Date64.WholeDays xs
  | .other _ => True

end Silmaril.Formats.Feather.V2.Temporal.Time.Mixed
