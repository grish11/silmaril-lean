module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Int64 (Cell)
open Parquet.WholeFile.Ordered.V2Int64.Ipc
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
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

private theorem read_slots (c : Column) (req : c.Required) (node : Nat) :
    readSlots node (c.declaration.2 == .optional) (.wire .int64) access.int64 c.cells = .ok c.slots := by
  have read (x : Option Int64) (mem : x ∈ c.slots) (i : Nat) :
      readSlot node (c.declaration.2 == .optional) (.wire .int64) access.int64 i (some (x.map Value.int64)) =
        .ok x := by
    cases x with
    | some _ => rfl
    | none =>
      cases k : c.declaration.2 with
      | optional => rfl
      | required => cases req k none mem
  simpa only [Column.cells, readSlots, List.map_id] using
    indexed c.slots (fun x => some (x.map Value.int64)) id _ read

private theorem validity_bits (c : Column) : c.cells.map Slot.valid = c.bits := by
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
  count : next.parts.size = p.parts.size + 2 * cs.length
  bytes : next.bodyBytes = p.bodyBytes + cs.length * extent n
  slots : next.slots = p.slots + cs.length * n

private theorem plan_one (p : Plan) (c : Column) (n d : Nat)
    (load : Unit → Except Error (List (Slot Value))) (loaded : load () = .ok c.cells)
    (len : c.slots.length = n) (req : c.Required)
    (fields : p.nodes.size < ipc.schema.ipc.fields) (signed : n < 2^63) (cap : p.slots + n ≤ ipc.slots)
    (metadata : checkMetadata ipc.schema.ipc (p.nodes.size + 1) (p.parts.size + 2) = .ok ())
    (small : p.bodyBytes + extent n < 2^63)
    (room : p.bodyBytes + extent n ≤ ipc.schema.ipc.bodyBytes) :
    ∃ next, planField access ipc (d + 1) n (field c.declaration) load p = .ok next ∧
      Extends p next [c] n := by
  have valid := validity_bits c
  have size : c.cells.length = n := by simp [Column.cells, len]
  have full := body small room
  have read := read_slots c req p.nodes.size
  simp only [extent, ← Nat.add_assoc] at full
  change checkMetadata _ _ (p.parts.size + 1 + 1) = .ok () at metadata
  have admit : admitNode ipc p (.wire .int64) n = .ok () := by
    simp only [↓reduceIte, admitNode, Nat.not_le.mpr fields, Nat.not_le.mpr signed, Nat.not_lt.mpr cap, metadata,
      Arrow.RecursiveSchema.Batch.payloadBytes, full, bind, Except.bind]
  have arity : Arrow.RecursiveSchema.Writer.kindArity (.wire .int64) 0 = true := rfl
  simp only [field, planField, show access.kind = id from rfl, id_eq, List.length_nil, arity,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, admit, loaded, read, bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  constructor <;> simp [Plan.pushWords, startNode, valid, size, Column.node, Column.pieces,
    extent, Part.encode, len, Nat.add_assoc]

/-- Reserve space for all remaining columns. Every per-node check
uses a prefix of these final nonnegative extents. -/
private structure Room (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (n : Nat)
    (p : Plan) (cs : List Column) : Prop where
  fields : p.nodes.size + cs.length ≤ ipc.schema.ipc.fields
  slots : p.slots + cs.length * n ≤ ipc.slots
  metadata : Arrow.MetadataWriter.Wire.batchSize (p.nodes.size + cs.length)
      (p.parts.size + 2 * cs.length) ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : Arrow.MetadataWriter.Wire.batchSize (p.nodes.size + cs.length)
      (p.parts.size + 2 * cs.length) < 2^31
  body : p.bodyBytes + cs.length * extent n ≤ ipc.schema.ipc.bodyBytes
  signedBody : p.bodyBytes + cs.length * extent n < 2^63

private theorem plan_columns (cs : List Column) (rs : List (List (Option Value))) (n depth : Nat)
    (signed : n < 2^63) (fuel : cs ≠ [] → depth > 0)
    (well : ∀ c ∈ cs, c.slots.length = n ∧ c.Required)
    (start : Nat) (p : Plan) (room : Room ipc n p cs)
    (wide : ∀ r ∈ rs, start + cs.length ≤ r.length)
    (atCol : ∀ j (hj : j < cs.length), rs.map (·[start + j]?) = cs[j].cells) :
    ∃ next, planColumns (planField access ipc depth n) (rs.map fun r => some r.toArray)
      (cs.map fun c => field c.declaration) start p = .ok next ∧ Extends p next cs n := by
  induction cs generalizing start p with
  | nil => exact ⟨p, rfl, by constructor <;> simp⟩
  | cons c cs ih =>
    cases depth with
    | zero => simp at fuel
    | succ d =>
      rw [List.forall_mem_cons] at well
      obtain ⟨width, budget, metadata, metaSmall, bytes, small⟩ := room
      simp only [List.length_cons, Nat.succ_mul, Nat.mul_succ,
        Arrow.MetadataWriter.Wire.batchSize] at width budget metadata metaSmall bytes small
      have admit := metadata_ok (ipc := ipc) (n := p.nodes.size + 1) (b := p.parts.size + 2)
        (by unfold Arrow.MetadataWriter.Wire.batchSize; omega) (by unfold Arrow.MetadataWriter.Wire.batchSize; omega)
      have step (load : Unit → Except Error (List (Slot Value))) (loaded : load () = .ok c.cells) :
          ∃ next, (planField access ipc (d + 1) n (field c.declaration) load p >>= fun mid =>
            planColumns (planField access ipc (d + 1) n) (rs.map fun r => some r.toArray)
              (cs.map fun c => field c.declaration) (start + 1) mid) = .ok next ∧ Extends p next (c :: cs) n := by
        obtain ⟨mid, first, nodes, pieces, count, bodySize, slots⟩ :=
          plan_one p c n d load loaded well.1.1 well.1.2 (by omega) signed (by omega) admit (by omega) (by omega)
        have added : mid.nodes.size = p.nodes.size + 1 := by simpa using congrArg List.length nodes
        simp only [List.length_singleton, Nat.one_mul, Nat.mul_one] at count bodySize slots
        have rest : Room ipc n mid cs := by
          constructor <;> simp only [Arrow.MetadataWriter.Wire.batchSize, added, count, bodySize, slots] <;> omega
        obtain ⟨next, walk, ns, ps, len, body, total⟩ :=
          ih (by simp) well.2 (start + 1) mid rest (by intro r h; have := wide r h; simp at this; omega)
            (by
              intro j hj
              rw [show start + 1 + j = start + (j + 1) by omega]
              exact atCol (j + 1) (by simpa using hj))
        refine ⟨next, by rw [first]; exact walk, ?_⟩
        constructor <;> simp [ns, ps, nodes, pieces, len, count, body, bodySize, total, slots, Nat.succ_mul,
          Nat.mul_succ, Nat.add_assoc, Nat.add_comm n, Nat.add_comm (extent n)]
        omega
      simp only [List.map_cons, planColumns]
      apply step
      have position : rs.map (·[start]?) = c.cells := atCol 0 (by simp)
      rw [← position]
      apply indexed
      intro r hr i
      have lt : start < r.length := by have := wide r hr; simp at this; omega
      simp [lt, pure, Except.pure]

private theorem plan (cs : List Column) (rs : List (List (Option Value))) (n : Nat)
    (caps : RecordBounds ipc cs.length n) (len : rs.length = n)
    (well : ∀ c ∈ cs, c.slots.length = n ∧ c.Required)
    (wide : ∀ r ∈ rs, r.length = cs.length)
    (atCol : ∀ j (hj : j < cs.length), rs.map (·[j]?) = cs[j].cells) :
    ∃ p, planWith access ipc ⟨cs.map fun c => field c.declaration⟩ ⟨n, rs⟩ = .ok p ∧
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
  obtain ⟨p, walk, result⟩ := plan_columns cs rs n ipc.schema.depth caps.signedRows
    (fun h => caps.depth (List.length_pos_iff.mpr h))
    well 0 {} room
    (fun r h => by simp [wide r h]) (by simpa only [Nat.zero_add] using atCol)
  refine ⟨p, ?_, result⟩
  simp only [planWith, Nat.not_lt.mpr caps.rowsCap, Nat.not_le.mpr caps.signedRows, len,
    ne_eq, not_true_eq_false, List.length_map, Nat.not_lt.mpr caps.fields, empty, checkColumns, Nat.zero_add,
    caps.slots, depth, Bool.false_eq_true, ↓reduceIte, rows, bind, Except.bind, List.map_map, Function.comp_def, walk]

variable {s : Parquet.WholeFile.Ordered.V2Int64.Schema} (g : Scan.Columns s Cell)

public theorem plan_record (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount) :
    ∃ p, planWith access ipc (schema s) (batch g) = .ok p ∧
      encode g.rowCount p = record g.rowCount (columns g) ∧
      p.parts.size = 2 * s.width ∧ p.bodyBytes = s.width * extent g.rowCount := by
  let cs := columns g
  let rs := (batch g).rows
  have len : cs.length = s.width := List.length_ofFn
  have fs : (schema s).fields = cs.map (fun c => field c.declaration) := by
    simp [schema, cs, columns, Function.comp_def]
  have well : ∀ c ∈ cs, c.slots.length = g.rowCount ∧ c.Required := by
    intro c h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨g.length_eq _, slots j⟩
  have wide : ∀ r ∈ rs, r.length = cs.length := by
    intro r h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp [row, len]
  have atCol : ∀ j (hj : j < cs.length), rs.map (·[j]?) = cs[j].cells := by
    intro j hj
    simp only [cs, columns, List.getElem_ofFn]
    exact batch_column g ⟨j, len ▸ hj⟩
  obtain ⟨p, ok, nodes, parts, count, size, _⟩ :=
    plan (ipc := ipc) cs rs g.rowCount (by rw [len]; exact caps) (batch_count g).2 well wide atCol
  rw [← fs] at ok
  refine ⟨p, ok, ?_, by simpa [len] using count, by simpa [len] using size⟩
  simp [encode, record, nodes, parts, cs]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
