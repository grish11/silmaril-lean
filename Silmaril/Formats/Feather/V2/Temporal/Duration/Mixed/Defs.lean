module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs

/-! Independent little-endian Schema, uncompressed RecordBatch and
column witnesses. The assignment covers the original node and buffer
vectors. Physical membership permits invalid present Time or DATE64
words so that their semantic checks remain separate. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed

open Arrow

inductive FieldAt (s : KBytes) (pos : Nat) : Field → Prop where
  | duration {name u} : Duration.FieldAt s pos ⟨name, u⟩ → FieldAt s pos ⟨name, .duration u⟩
  | other {name k} : Time.Mixed.FieldAt s pos ⟨name, k⟩ → FieldAt s pos ⟨name, .other k⟩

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
  | duration (unit : TimeUnit) (ticks : Counts)
  | other (column : Time.Mixed.Raw)

/-- The signed eight-byte layout is independent of the unit. A masked
slot still has a full word in the original values descriptor. -/
structure WordsAt (body : KBytes) (bm data : Buffer) (xs : Counts) : Prop where
  bits : bm.length = 0 ∨ xs.length ≤ 8 * bm.length
  words : 8 * xs.length ≤ data.length
  slots : List.Forall₂ (Date64.Slot (Body.sliceBuffer body bm) (Body.sliceBuffer body data))
    (List.range xs.length) xs

inductive Physical (body : KBytes) {rows : Nat} (g : MixedFlat.Group rows) : Field → Raw → Prop where
  | duration {name u xs bm data} :
      g.buffers = [bm, data] → g.node = ⟨xs.length, xs.countP Option.isNone⟩ →
      WordsAt body bm data xs → Physical body g ⟨name, .duration u⟩ (.duration u xs)
  | other {name k x} : Time.Mixed.Physical body g ⟨name, k⟩ x →
      Physical body g ⟨name, .other k⟩ (.other x)

/-- Schema, record metadata and assignment before reading any words. -/
structure LayoutAt (ipc : Limits) (sch msg body : KBytes) where
  fields : List Field
  header : SchemaMessage ipc sch fields
  batch : RecordBatch
  metadata : Metadata.BatchAt ipc msg batch body.len
  source : body.wf = true
  aligned : body.len % 8 = 0
  size : body.len ≤ ipc.bodyBytes
  ordered : BuffersFit body.len 0 batch.buffers
  assignment : MixedFlat.Assignment batch.rowCount (fields.map Field.layout) batch.nodes [] batch.buffers

structure RecordAt (ipc : Limits) (sch msg body : KBytes) extends LayoutAt ipc sch msg body where
  values : List Raw
  columns : List.Forall₂ (fun p x => Physical body p.2 p.1 x) (fields.zip assignment.groups) values

inductive Observes : Raw → Column → Prop where
  | duration {u xs} : Observes (.duration u xs) (.duration u xs)
  | other {x c} : Time.Mixed.Observes x c → Observes (.other x) (.other c)

/-- Only companions have semantic restrictions on present values. -/
def Valid : Raw → Prop
  | .duration _ _ => True
  | .other x => Time.Mixed.Valid x

end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed
