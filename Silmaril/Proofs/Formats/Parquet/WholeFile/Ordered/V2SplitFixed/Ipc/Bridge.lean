module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Thms
import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc

open Silmaril.Formats Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema (WidthOK)

variable {s : Schema} {l : Limits} {r : Root} {o : Stream.Limits}

public theorem position (f : File l r) (i : Fin f.schema.width) :
    f.metadata.schema.tail[i.val]? = some (leaf (f.schema.kind i)) ∧
      (fields f.schema)[i.val]? = some (field f.schema i) ∧ WidthOK (field f.schema i).width := by
  have pos : f.metadata.schema.tail[i.val]? = some (leaf (f.schema.kind i)) := by simp [f.leaves]
  obtain ⟨_, w, desc⟩ := f.toSource.leaf_at pos
  have width := desc.declared
  simp only [leaf, Option.some.injEq, Int.ofNat_inj] at width
  subst w
  exact ⟨pos, by simp [fields], desc.positive, desc.bounded⟩

public theorem slots (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) :
    let c : Record.Column := ⟨field f.schema i, g.values i⟩
    (batch g).columns[i.val]? = some c ∧ c.Shape g.rowCount := by
  refine ⟨by simp [batch], (position f i).2.2, g.length_eq i, ?_⟩
  intro x hx
  cases x with
  | some v => exact f.cell_width g mem i v hx
  | none =>
    cases rep : (f.schema.kind i).2.layout with
    | optional => simp [Fits, field, rep]
    | required => have impossible := f.required g mem i rep none hx; contradiction

private theorem names (g : Scan.Columns s Cell) :
    (batch g).columns.map Record.Column.field = fields s := by
  simp [batch, fields, List.map_ofFn, Function.comp_def]

private theorem body_eq (g : Scan.Columns s Cell) :
    Record.bodyExtent g.rowCount (batch g).columns = bodyBytes s g.rowCount := by
  rw [bodyBytes, ← names g, List.map_map]
  rfl

private theorem size_eq (g : Scan.Columns s Cell) : (batch g).size = recordBytes s g.rowCount := by
  have count : (batch g).columns.length = s.width := by simp [batch]
  unfold Stream.Batch.size recordBytes
  rw [count, show (batch g).rows = g.rowCount from rfl, body_eq]

public theorem accounting (f : File l r) :
    (f.groups.map batch).map Stream.Batch.rows = cuts f ∧
      Stream.byteCount (fields f.schema) (f.groups.map batch) = streamBytes f.schema (cuts f) := by
  have counts : f.groups.map (·.rowCount) = cuts f := f.counts.1
  rw [← counts, Stream.byteCount, streamBytes]
  simp only [List.map_map, Function.comp_def, size_eq]
  exact ⟨rfl, trivial⟩

public theorem admission (f : File l r) :
    Stream.Admitted o (fields f.schema) (f.groups.map batch) ↔ Bounds o f.schema (cuts f) := by
  obtain ⟨rows, size⟩ := accounting f
  have count : (fields f.schema).length = f.schema.width := by simp [fields]
  have len (g : Scan.Columns f.schema Cell) : (batch g).columns.length = f.schema.width := by simp [batch]
  constructor
  · intro h
    refine ⟨count ▸ h.schema.fields, h.schema.signed, h.schema.budget, ?_, ?_⟩
    · intro n mem
      rw [← rows] at mem
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
      have bounds := (h.records b hb).2.2
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hb
      rwa [len g, show (batch g).rows = g.rowCount from rfl, body_eq] at bounds
    · simpa only [count, rows, size] using h.totals
  · intro h
    refine ⟨⟨?_, count.symm ▸ h.count, h.signedMetadata, h.metadata⟩, ?_, ?_⟩
    · intro d mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact (position f i).2.2
    · intro b mem
      have bound := h.records b.rows (rows ▸ List.mem_map_of_mem mem)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
      refine ⟨names g, ?_, ?_⟩
      · intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact (slots f g hg i).2
      · rw [len g, show (batch g).rows = g.rowCount from rfl, body_eq]
        exact bound
    · simpa only [count, rows, size] using h.aggregate

public theorem convert_iff (f : File l r) {bytes : KBytes} :
    convert l o f.schema f.bytes = .ok bytes ↔
      Bounds o f.schema (cuts f) ∧ bytes = Stream.wire (fields f.schema) (f.groups.map batch) := by
  simp only [convert, f.readAll_eos.1]
  rw [← admission f, ← Stream.emit_iff]
  cases Stream.emit o (fields f.schema) (f.groups.map batch) <;> simp [Except.mapError]

public theorem file_readback (f : File l r) (caps : Bounds o f.schema (cuts f)) :
    let bytes := Stream.wire (fields f.schema) (f.groups.map batch)
    let t := Stream.expected (fields f.schema) (f.groups.map batch)
    convert l o f.schema f.bytes = .ok bytes ∧ Stream.read o bytes = .ok t ∧
      Stream.Prefix o bytes t ∧ Arrow.StreamWriter.Window Arrow.StreamWriter.eos bytes t.eosOffset ∧
      t.eosOffset + 8 = bytes.len ∧ bytes.len = streamBytes f.schema (cuts f) ∧
      t.fields = fields f.schema ∧ t.batches = f.groups.map batch ∧ t.records.map Record.Result.rows = cuts f := by
  have admitted := (admission f).mpr caps
  obtain ⟨pre, marker, last⟩ := Stream.original admitted
  obtain ⟨observed, rows⟩ := Stream.observations (fields f.schema) (f.groups.map batch)
  exact ⟨(convert_iff f).mpr ⟨caps, rfl⟩, (Stream.roundtrip admitted).2, pre, marker, last,
    (Stream.extent admitted).2.1.trans (accounting f).2, rfl, observed, rows.trans (accounting f).1⟩

private theorem positions_at (gs : List (Scan.Columns s Cell)) (j start : Nat) (h : j < gs.length) :
    (Stream.positions start (gs.map batch))[j]? = some ⟨gs[j].rowCount, (batch gs[j]).columns,
      start + ((gs.take (j + 1)).map (fun g => recordBytes s g.rowCount)).sum⟩ := by
  induction gs generalizing start j with
  | nil => simp at h
  | cons g gs ih =>
    cases j with
    | zero => simp [Stream.positions, size_eq]; rfl
    | succ j =>
      simpa [Stream.positions, size_eq, Nat.add_assoc] using ih j (start + (batch g).size) (by simpa using h)

public theorem group_at (f : File l r) (j : Nat) (h : j < f.groups.length) :
    let g := f.groups[j]
    let next := Stream.schemaEnd (fields f.schema) + (((cuts f).take (j + 1)).map (recordBytes f.schema)).sum
    (Stream.expected (fields f.schema) (f.groups.map batch)).records[j]? =
      some ⟨g.rowCount, (batch g).columns, next⟩ := by
  have counts : f.groups.map (·.rowCount) = cuts f := f.counts.1
  simp only [Stream.expected, ← counts, ← List.map_take, List.map_map, Function.comp_def]
  exact positions_at f.groups j _ h

public theorem zero_rows (f : File l r) (caps : Bounds o f.schema (cuts f))
    (empty : ∀ n ∈ cuts f, n = 0) :
    (Stream.wire (fields f.schema) (f.groups.map batch)).len =
      Stream.schemaEnd (fields f.schema) +
        f.metadata.rowGroups.length * (8 + Record.metadataSize f.schema.width) + 8 := by
  have zero : ∀ b ∈ f.groups.map batch, b.rows = 0 := by
    intro b mem
    exact empty b.rows ((accounting f).1 ▸ List.mem_map_of_mem mem)
  rw [Stream.zero_rows ((admission f).mpr caps) zero]
  simp [fields, f.ordered.length_eq]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc
