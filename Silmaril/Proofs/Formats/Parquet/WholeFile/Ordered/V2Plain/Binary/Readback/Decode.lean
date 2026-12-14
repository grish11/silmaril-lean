module

public import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Layout
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Plain.Binary (field value)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer (Column)
open Arrow.RecursiveSchema
open Batch.Rows (readCellWith IndexedColumn)
open Batch.Semantics (decodeColumnsWith decodeColumnWith readPresence)
open Binary.Batch (decoder)
open Binary.Rows (index projector)

@[expose] public def Required (c : Column) :=
  c.declaration.2.layout = .required → ∀ x ∈ c.slots, x.isSome

/-- The two outer options assert that the slot and the requested field
exist. The innermost option represents a possibly null logical cell. -/
@[expose] public def Recovers (depth : Nat) (c : Column) (p : Batch.Semantics.Column Binary.Batch.Payload) :=
  ∀ j < c.slots.length, ∃ v, readCellWith projector depth (IndexedColumn.ofColumnWith index p) j = .ok v ∧
    c.cells[j]? = some (some v)

variable {c : Column} {body : KBytes} {v : Arrow.Buffer}

private theorem mask (r : Region body v (Arrow.Writer.emitBitmap c.bits))
    (req : Required c) (i : Nat) :
    readPresence body i c.node v (c.declaration.2.layout == .optional) (Array.replicate c.slots.length true) =
      .ok (presence c.bits) := by
  have allowed : (c.declaration.2.layout == .optional) = false → ∀ x ∈ c.bits, x.isSome = true := by
    intro h x hx
    have layout : c.declaration.2.layout = .required := by cases k : c.declaration.2.layout <;> simp_all
    obtain ⟨s, mem, rfl⟩ := List.mem_map.mp hx
    simpa using req layout s mem
  simpa [Column.node, Column.bits] using bitmap r i _ allowed

private theorem signed_cell (name : String) (l : Parquet.FlatColumn.Layout) (xs : List (Option Int32)) (d : Nat) :
    Recovers (d + 1) ⟨(name, .int32 l), xs⟩ (.node (presence (xs.map (Option.map fun _ => ())))
      (.standard (.int32 (xs.map (·.getD 0)))) []) := by
  intro j hj
  change j < xs.length at hj
  refine ⟨xs[j].map Binary.Rows.Value.int32, ?_, ?_⟩
  · simp only [IndexedColumn.ofColumnWith, List.map_nil, readCellWith]
    cases h : xs[j] <;> simp [presence, hj, h, projector, index, Binary.Rows.branch, Binary.Rows.readLeaf,
      Batch.Rows.IndexedPayload.ofPayload, Batch.Rows.primitiveCell, bind, Except.bind, pure, Except.pure, Except.map]
  · simp [Column.cells, Parquet.WholeFile.Value, hj]; rfl

private theorem binary_cell (name : String) (l : Parquet.FlatColumn.Layout) (xs : List (Option Bytes))
    (vs : List (Option KBytes)) (d : Nat) (same : vs.map (Option.map KBytes.toList) = xs.map (Option.map Bytes.toList)) :
    Recovers (d + 1) ⟨(name, .byteArray l), xs⟩ (.node (presence (xs.map (Option.map fun _ => ()))) (.binary vs) []) := by
  intro j hj
  change j < xs.length at hj
  have len : vs.length = xs.length := by simpa using congrArg List.length same
  have hv : j < vs.length := len.symm ▸ hj
  have eq : vs[j].map KBytes.toList = xs[j].map Bytes.toList := by
    simpa [hj, hv] using congrArg (fun ys => ys[j]?) same
  refine ⟨xs[j].map (fun b => Binary.Rows.Value.binary b.toList), ?_, ?_⟩
  · simp only [IndexedColumn.ofColumnWith, List.map_nil, readCellWith]
    cases h : xs[j] <;> cases k : vs[j] <;> simp [h, k] at eq
    all_goals simp [presence, hj, hv, h, k, projector, index, Binary.Rows.branch, Binary.Rows.readLeaf,
      pure, Except.pure, Except.map, eq]
  · simp [Column.cells, Parquet.WholeFile.Value, hj]; rfl

private theorem decode_one {layout : Batch.FieldLayout Binary.Batch.Layout.Payload} (wire : LayoutOf body c layout)
    (req : Required c) (small : c.dataSize < 2^31) (i d : Nat) :
    ∃ p, decodeColumnWith decoder body (d + 1) (Array.replicate c.slots.length true) i (field c.declaration) layout =
      .ok (p, i + 1) ∧ Recovers (d + 1) c p := by
  cases wire with
  | @signed name l xs v w bits data =>
    let c : Column := ⟨(name, .int32 l), xs⟩
    have bitmap := mask (c := c) bits req i
    let signed := xs.map (·.getD 0)
    have reg : Region body w (Arrow.Writer.emitWords 4 (signed.map (·.toUInt32.toNat))) := by
      simpa [signed, Function.comp_def] using data
    have read := words signed reg
    have payload : decoder.readPayload body i c.node (.wire .int32) (.standard (some w)) (presence c.bits) =
        .ok (.standard (.int32 signed)) := by
      have len : c.node.length = signed.length := by simp [c, Column.node, Parquet.WholeFile.Value, signed]
      simp [decoder, Binary.Batch.Layout.standardKind, Batch.Semantics.readPayloadFor, len, read, Except.map, Except.mapError]
    dsimp only [c, Parquet.WholeFile.Kind.layout] at bitmap payload
    simp only [field, decodeColumnWith, bitmap, payload, decodeColumnsWith, Except.mapError, bind, Except.bind,
      pure, Except.pure]
    exact ⟨_, rfl, signed_cell name l xs d⟩
  | @binary name l xs v o b bits offsets data =>
    let c : Column := ⟨(name, .byteArray l), xs⟩
    have bitmap := mask (c := c) bits req i
    obtain ⟨vs, read, same⟩ := octets xs c.node.nullCount small offsets data
    change Binary.Batch.readBinary body c.node o b (presence c.bits) = .ok vs at read
    have payload : decoder.readPayload body i c.node .binary (.binary o b) (presence c.bits) = .ok (.binary vs) := by
      simp [decoder, Binary.Batch.Layout.standardKind, read, Except.map, Except.mapError]
    dsimp only [c, Parquet.WholeFile.Kind.layout] at bitmap payload
    simp only [field, decodeColumnWith, bitmap, payload, decodeColumnsWith, Except.mapError, bind, Except.bind,
      pure, Except.pure]
    exact ⟨_, rfl, binary_cell name l xs vs d same⟩

public theorem decode_columns {cs : List Column} {ls : List (Batch.FieldLayout Binary.Batch.Layout.Payload)}
    (layouts : List.Forall₂ (LayoutOf body) cs ls) (n depth i : Nat)
    (fuel : cs ≠ [] → depth > 0)
    (well : ∀ c ∈ cs, c.slots.length = n ∧ Required c ∧ c.dataSize < 2^31) :
    ∃ ps next, decodeColumnsWith (.semantics ∘ Batch.Semantics.Error.shape)
      (decodeColumnWith decoder body depth (Array.replicate n true)) i (cs.map fun c => field c.declaration) ls =
      .ok (ps, next) ∧ List.Forall₂ (Recovers depth) cs ps := by
  induction layouts generalizing i with
  | nil => exact ⟨[], i, rfl, .nil⟩
  | @cons c l cs ls wire layouts ih =>
    cases depth with
    | zero => simp at fuel
    | succ d =>
      rw [List.forall_mem_cons] at well
      obtain ⟨p, read, each⟩ := decode_one wire well.1.2.1 well.1.2.2 i d
      rw [well.1.1] at read
      obtain ⟨ps, next, tail, rest⟩ := ih (i + 1) (by simp) well.2
      refine ⟨p :: ps, next, ?_, .cons each rest⟩
      simp only [List.map_cons, decodeColumnsWith, read, tail, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
