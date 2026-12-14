module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Arrow.RecursiveSchema.Batch.Writer hiding Column
open Arrow.RecursiveSchema.Binary.Stream.Writer (access)
open Arrow.RecursiveSchema.Binary.Rows (Value)

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private theorem indexed {α β γ : Type} (xs : List α) (inVal : α → β) (outVal : α → γ)
    (f : Nat → β → Except Error γ) (ok : ∀ x ∈ xs, ∀ i, f i (inVal x) = .ok (outVal x)) :
    (xs.map inVal).mapIdxM f = .ok (xs.map outVal) := by
  have walk (acc : Array γ) : List.mapIdxM.go f (xs.map inVal) acc = .ok (acc.toList ++ xs.map outVal) := by
    induction xs generalizing acc with
    | nil => simp [List.mapIdxM.go, pure, Except.pure]
    | cons x xs ih =>
      rw [List.forall_mem_cons] at ok
      simp [List.mapIdxM.go, ok.1, bind, Except.bind, ih ok.2]
  exact walk #[]

private theorem slots {α β : Type} (xs : List (Option α)) (nullable : Bool)
    (wrap : α → Value) (unwrap : Value → Option β) (out : α → β)
    (typed : ∀ v, unwrap (wrap v) = some (out v))
    (present : nullable = false → ∀ x ∈ xs, x.isSome) (node : Nat) (kind : Arrow.RecursiveSchema.Binary.Kind) :
    readSlots node nullable kind unwrap (xs.map fun x => some (x.map wrap)) = .ok (xs.map (Option.map out)) := by
  apply indexed
  intro x mem i
  cases x with
  | none => cases nullable <;> first | rfl | cases present rfl none mem
  | some v => simp [readSlot, typed]

private theorem validity (c : Column) : c.cells.map Slot.valid = c.bits := by
  rw [Column.cells, List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private theorem metadata_ok {n b : Nat} (small : Arrow.MetadataWriter.Wire.batchSize n b < 2^31)
    (cap : Arrow.MetadataWriter.Wire.batchSize n b ≤ ipc.schema.ipc.metadataBytes) :
    checkMetadata ipc.schema.ipc n b = .ok () := by
  simp only [↓reduceIte, checkMetadata, Nat.not_le.mpr small, Nat.not_lt.mpr cap, pure, Except.pure]

private theorem body {size : Nat} (small : size < 2^63) (cap : size ≤ ipc.schema.ipc.bodyBytes) :
    checkBody ipc size = .ok () := by simp only [↓reduceIte, checkBody, Nat.not_le.mpr small, Nat.not_lt.mpr cap]

/-- What a suffix of the positional traversal adds to an existing plan. -/
private structure Extends (p next : Plan) (cs : List Column) (n : Nat) : Prop where
  nodes : next.nodes.toList = p.nodes.toList ++ cs.map Column.node
  pieces : next.parts.toList.map Part.encode = p.parts.toList.map Part.encode ++ cs.flatMap Column.pieces
  count : next.parts.size = p.parts.size + (cs.map Column.bufferCount).sum
  extent : next.bodyBytes = p.bodyBytes + (cs.map Column.extent).sum
  slots : next.slots = p.slots + cs.length * n

private def present (c : Column) := c.declaration.2.layout = .required → ∀ x ∈ c.slots, x.isSome

private theorem one (p : Plan) (c : Column) (n d : Nat)
    (load : Unit → Except Error (List (Slot Value))) (loaded : load () = .ok c.cells)
    (len : c.slots.length = n) (req : present c)
    (fields : p.nodes.size < ipc.schema.ipc.fields) (signed : n < 2^63) (cap : p.slots + n ≤ ipc.slots)
    (metadata : checkMetadata ipc.schema.ipc (p.nodes.size + 1) (p.parts.size + c.bufferCount) = .ok ())
    (off : c.dataSize < 2^31) (small : p.bodyBytes + c.extent < 2^63)
    (room : p.bodyBytes + c.extent ≤ ipc.schema.ipc.bodyBytes) :
    ∃ next, planField access ipc (d + 1) n (Binary.field c.declaration) load p = .ok next ∧
      Extends p next [c] n := by
  have valid := validity c
  have size : c.cells.length = n := by simp [Column.cells, len]
  have needed : (c.declaration.2.layout == .optional) = false → ∀ x ∈ c.slots, x.isSome := by
    intro h
    apply req
    cases e : c.declaration.2.layout <;> simp_all
  have full := body small room
  obtain ⟨⟨name, k⟩, xs⟩ := c
  cases k with
  | int32 layout =>
    change List (Option Int32) at xs
    let c : Column := ⟨(name, .int32 layout), xs⟩
    have read : readSlots p.nodes.size (layout == .optional) (.wire .int32) access.int32 c.cells = .ok xs := by
      change readSlots _ _ _ _ (xs.map fun x => some (x.map Value.int32)) = .ok xs
      simpa [WholeFile.Kind.layout] using
        slots xs _ Value.int32 access.int32 id (fun _ => rfl) needed p.nodes.size (.wire .int32)
    change xs.length = n at len
    simp only [Column.extent, WholeFile.Value, len, ← Nat.add_assoc] at full
    change checkMetadata _ _ (p.parts.size + 1 + 1) = .ok () at metadata
    have admit : admitNode ipc p (.wire .int32) n = .ok () := by
      simp only [↓reduceIte, admitNode, Nat.not_le.mpr fields, Nat.not_le.mpr signed, Nat.not_lt.mpr cap, metadata,
        Arrow.RecursiveSchema.Batch.payloadBytes, full, bind, Except.bind]
    have arity : Arrow.RecursiveSchema.Writer.kindArity (.wire .int32) 0 = true := rfl
    dsimp only [c] at read
    simp only [Binary.field, planField, show access.kind = id from rfl, id_eq, List.length_nil, arity,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, admit, loaded, read, bind, Except.bind, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    constructor <;> simp [Plan.pushWords, startNode, valid, size, Column.node, Column.pieces, Column.payloads,
      Column.bufferCount, Column.extent, Part.encode, WholeFile.Value, len, Nat.add_assoc]
  | byteArray layout =>
    change List (Option Bytes) at xs
    let c : Column := ⟨(name, .byteArray layout), xs⟩
    have read : readSlots p.nodes.size (layout == .optional) .binary access.binary c.cells =
        .ok (xs.map (Option.map Bytes.toList)) :=
      slots xs _ (fun x => Value.binary x.toList) access.binary Bytes.toList (fun _ => rfl) needed _ _
    change xs.length = n at len
    change ((Column.windows xs).map List.length).sum < 2^31 at off
    simp only [Column.extent, WholeFile.Value, Column.dataSize, len, ← Nat.add_assoc] at full small room
    have base : checkBody ipc (p.bodyBytes + padded ((n + 7) / 8) + padded (4 * (n + 1))) = .ok () :=
      body (by omega) (by omega)
    change checkMetadata _ _ (p.parts.size + 1 + 2) = .ok () at metadata
    have admit : admitNode ipc p .binary n = .ok () := by
      simp only [↓reduceIte, admitNode, Nat.not_le.mpr fields, Nat.not_le.mpr signed, Nat.not_lt.mpr cap, metadata,
        base, bind, Except.bind]
    have arity : Arrow.RecursiveSchema.Writer.kindArity .binary 0 = true := rfl
    have windows : (xs.map (Option.map Bytes.toList)).map (·.getD []) = Column.windows xs := by
      simp [Column.windows, Function.comp_def]
    have length : (Column.windows xs).length = n := by simp [Column.windows, len]
    dsimp only [c] at read
    simp only [Binary.field, planField, show access.kind = id from rfl, id_eq, List.length_nil, arity,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, admit, loaded, read, bind, Except.bind, windows]
    simp only [appendBinary, off, ↓reduceDIte, startNode, size, valid, Part.size, List.length_map, length,
      full, bind, Except.bind, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    constructor <;> simp [Column.node, Column.pieces, Column.payloads, Column.dataSize, Column.bufferCount,
      Column.extent, Part.encode, WholeFile.Value, len, Nat.add_assoc]

/-- Reserve space for all remaining columns. Every per-node check
uses a prefix of these final nonnegative extents. -/
private structure Room (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (n : Nat)
    (p : Plan) (cs : List Column) : Prop where
  fields : p.nodes.size + cs.length ≤ ipc.schema.ipc.fields
  slots : p.slots + cs.length * n ≤ ipc.slots
  metadata : Arrow.MetadataWriter.Wire.batchSize (p.nodes.size + cs.length)
      (p.parts.size + (cs.map Column.bufferCount).sum) ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : Arrow.MetadataWriter.Wire.batchSize (p.nodes.size + cs.length)
      (p.parts.size + (cs.map Column.bufferCount).sum) < 2^31
  body : p.bodyBytes + (cs.map Column.extent).sum ≤ ipc.schema.ipc.bodyBytes
  signedBody : p.bodyBytes + (cs.map Column.extent).sum < 2^63

private theorem traverse (cs : List Column) (rs : List (List (Option Value))) (n depth : Nat)
    (signed : n < 2^63) (fuel : cs ≠ [] → depth > 0)
    (well : ∀ c ∈ cs, c.slots.length = n ∧ present c ∧ c.dataSize < 2^31)
    (start : Nat) (p : Plan) (room : Room ipc n p cs)
    (wide : ∀ r ∈ rs, start + cs.length ≤ r.length)
    (atCol : ∀ j (hj : j < cs.length), rs.map (·[start + j]?) = cs[j].cells) :
    ∃ next, planColumns (planField access ipc depth n) (rs.map fun r => some r.toArray)
      (cs.map fun c => Binary.field c.declaration) start p = .ok next ∧ Extends p next cs n := by
  induction cs generalizing start p with
  | nil => exact ⟨p, rfl, by constructor <;> simp⟩
  | cons c cs ih =>
    cases depth with
    | zero => simp at fuel
    | succ d =>
      rw [List.forall_mem_cons] at well
      obtain ⟨width, budget, metadata, metaSmall, bytes, small⟩ := room
      simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons,
        Arrow.MetadataWriter.Wire.batchSize] at width budget metadata metaSmall bytes small
      have admit := metadata_ok (ipc := ipc) (n := p.nodes.size + 1) (b := p.parts.size + c.bufferCount)
        (by unfold Arrow.MetadataWriter.Wire.batchSize; omega) (by unfold Arrow.MetadataWriter.Wire.batchSize; omega)
      have step (load : Unit → Except Error (List (Slot Value))) (loaded : load () = .ok c.cells) :
          ∃ next, (planField access ipc (d + 1) n (Binary.field c.declaration) load p >>= fun mid =>
            planColumns (planField access ipc (d + 1) n) (rs.map fun r => some r.toArray)
              (cs.map fun c => Binary.field c.declaration) (start + 1) mid) = .ok next ∧ Extends p next (c :: cs) n := by
        obtain ⟨mid, first, nodes, pieces, count, extent, slots⟩ :=
          one p c n d load loaded well.1.1 well.1.2.1 (by omega) signed (by omega) admit well.1.2.2 (by omega) (by omega)
        have added : mid.nodes.size = p.nodes.size + 1 := by simpa using congrArg List.length nodes
        simp only [List.map_singleton, List.sum_singleton, List.length_singleton, Nat.one_mul] at count extent slots
        have rest : Room ipc n mid cs := by
          constructor <;> simp only [Arrow.MetadataWriter.Wire.batchSize, added, count, extent, slots] <;> omega
        obtain ⟨next, walk, ns, ps, len, body, total⟩ :=
          ih (by simp) well.2 (start + 1) mid rest (by intro r h; have := wide r h; simp at this; omega)
            (by
              intro j hj
              rw [show start + 1 + j = start + (j + 1) by omega]
              exact atCol (j + 1) (by simpa using hj))
        refine ⟨next, by rw [first]; exact walk, ?_⟩
        constructor <;> simp [ns, ps, nodes, pieces, len, count, body, extent, total, slots, Nat.succ_mul,
          Nat.add_assoc, Nat.add_comm n]
      simp only [List.map_cons, planColumns]
      apply step
      have position : rs.map (·[start]?) = c.cells := atCol 0 (by simp)
      rw [← position]
      apply indexed
      intro r hr i
      have lt : start < r.length := by have := wide r hr; simp at this; omega
      simp [lt, pure, Except.pure]

private theorem plan (cs : List Column) (rs : List (List (Option Value))) (n : Nat)
    (caps : RecordBounds ipc n cs) (len : rs.length = n)
    (well : ∀ c ∈ cs, c.slots.length = n ∧ present c)
    (wide : ∀ r ∈ rs, r.length = cs.length)
    (atCol : ∀ j (hj : j < cs.length), rs.map (·[j]?) = cs[j].cells) :
    ∃ p, planWith access ipc ⟨cs.map fun c => Binary.field c.declaration⟩ ⟨n, rs⟩ = .ok p ∧
      Extends {} p cs n := by
  have room : Room ipc n {} cs := by
    constructor <;> simp only [Array.size_empty, Nat.zero_add]
    all_goals first | exact caps.fields | exact caps.slots | exact caps.metadata | exact caps.signedMetadata
                    | exact caps.body | exact caps.signedBody
  have empty : checkMetadata ipc.schema.ipc 0 0 = .ok () := by
    have h := caps.metadata
    unfold metadataSize Arrow.MetadataWriter.Wire.batchSize at h
    apply metadata_ok <;> unfold Arrow.MetadataWriter.Wire.batchSize <;> omega
  have depth : (cs.length > 0 && ipc.schema.depth == 0) = false := by
    have h := caps.depth
    simp
    omega
  have rows : rs.mapIdxM (rowArray cs.length fun slot actual => .rowWidth slot cs.length actual) =
      .ok (rs.map List.toArray) := by
    simpa only [List.map_id] using indexed rs id List.toArray
      (rowArray cs.length fun slot actual => .rowWidth slot cs.length actual)
      (fun r hr _ => by simp [rowArray, wide r hr])
  obtain ⟨p, walk, result⟩ := traverse cs rs n ipc.schema.depth caps.signedRows
    (fun h => caps.depth (List.length_pos_iff.mpr h))
    (fun c h => ⟨(well c h).1, (well c h).2, caps.offsets c h⟩) 0 {} room
    (fun r h => by simp [wide r h]) (by simpa only [Nat.zero_add] using atCol)
  refine ⟨p, ?_, result⟩
  simp only [planWith, Nat.not_lt.mpr caps.rowsCap, Nat.not_le.mpr caps.signedRows, len,
    ne_eq, not_true_eq_false, List.length_map, Nat.not_lt.mpr caps.fields, empty, checkColumns, Nat.zero_add,
    caps.slots, depth, Bool.false_eq_true, ↓reduceIte, rows, bind, Except.bind, List.map_map, Function.comp_def, walk]

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  (g : Scan.Columns file.schema WholeFile.Value)

public theorem plan_record (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    ∃ p, planWith access ipc (Binary.schema q) (Binary.batch q g) = .ok p ∧
      encode g.rowCount p = record g.rowCount (columns q g) ∧
      p.parts.size = ((columns q g).map Column.bufferCount).sum ∧
      p.bodyBytes = ((columns q g).map Column.extent).sum := by
  let cs := columns q g
  let rs := (Binary.batch q g).rows
  have len : cs.length = q.width := List.length_ofFn
  have fs : (Binary.schema q).fields = cs.map (fun c => Binary.field c.declaration) := by
    simp [Binary.schema, cs, columns, Function.comp_def]
  have well : ∀ c ∈ cs, c.slots.length = g.rowCount ∧ present c := by
    intro c h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨g.length_eq _, Binary.required file g mem (q.index j)⟩
  have wide : ∀ r ∈ rs, r.length = cs.length := by
    intro r h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp [Binary.row, len]
  have atCol : ∀ j (hj : j < cs.length), rs.map (·[j]?) = cs[j].cells := by
    intro j hj
    simp only [cs, columns, List.getElem_ofFn]
    exact Binary.batch_column q g ⟨j, len ▸ hj⟩
  obtain ⟨p, ok, nodes, parts, count, extent, _⟩ := plan cs rs g.rowCount caps (Binary.batch_count q g).2 well wide atCol
  rw [← fs] at ok
  refine ⟨p, ok, ?_, by simpa using count, by simpa using extent⟩
  simp [encode, record, nodes, parts, cs]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
