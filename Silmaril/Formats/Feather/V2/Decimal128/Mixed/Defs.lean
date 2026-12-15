module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Defs

/-! Independent little-endian Schema, uncompressed RecordBatch and
column witnesses. The assignment covers the original node and buffer
vectors. [Decimal](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L225-L239)
parameters belong to the field at each ordinal. Raw membership imposes
neither decimal precision checks nor companion value checks. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed

open Arrow Temporal

inductive FieldAt (s : KBytes) (pos : Nat) : Field → Prop where
  | decimal {name params} :
      Decimal128.FieldAt s pos ⟨name, params⟩ → FieldAt s pos ⟨name, .decimal params⟩
  | other {name k} : Duration.Mixed.FieldAt s pos ⟨name, k⟩ → FieldAt s pos ⟨name, .other k⟩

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
  | decimal (params : Parameters) (xs : Coefficients)
  | other (column : Duration.Mixed.Raw)

/-- The signed sixteen-byte layout is independent of precision and scale. A masked
slot still has a full word in the original values descriptor. -/
structure WordsAt (body : KBytes) (bm data : Buffer) (xs : Coefficients) : Prop where
  bits : bm.length = 0 ∨ xs.length ≤ 8 * bm.length
  words : 16 * xs.length ≤ data.length
  slots : List.Forall₂ (Decimal128.Slot (Body.sliceBuffer body bm) (Body.sliceBuffer body data))
    (List.range xs.length) xs

inductive Physical (body : KBytes) {rows : Nat} (g : MixedFlat.Group rows) : Field → Raw → Prop where
  | decimal {name params xs bm data} :
      g.buffers = [bm, data] → g.node = ⟨xs.length, xs.countP Option.isNone⟩ →
      WordsAt body bm data xs → Physical body g ⟨name, .decimal params⟩ (.decimal params xs)
  | other {name k x} : Duration.Mixed.Physical body g ⟨name, k⟩ x →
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
  | decimal {params xs} : Observes (.decimal params xs) (.decimal params xs)
  | other {x c} : Duration.Mixed.Observes x c → Observes (.other x) (.other c)

/-- Physical decimal readback retains the existing validity checks on companions. -/
def Valid : Raw → Prop
  | .decimal _ _ => True
  | .other x => Duration.Mixed.Valid x

/-- The checked path additionally tests each decimal against its own
precision. Masked coefficients never contribute. -/
def Fits : Raw → Prop
  | .decimal p xs => FitsPrecision p xs
  | .other _ => True

end Silmaril.Formats.Feather.V2.Decimal128.Mixed
