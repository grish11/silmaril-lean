module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
import Silmaril.Formats.Arrow.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered V2Double.Ipc.Record
open Arrow.MetadataWriter
open Arrow.RecursiveSchema.Binary.Rows (Value)
open V2Int64.Ipc.Record (columns record Column extent)

variable {s : V2Double.Schema} (g : Scan.Columns s V2Double.Cell)

public theorem carrier_eq {l : Arrow.Limits} {input : KBytes} (b : Float64Schema.Binding l input)
    (h : b.fields = fields s) : carrier b = V2Int64.Ipc.schema s := by
  simp only [carrier, h, fields, List.map_ofFn, Function.comp_def, V2Int64.Ipc.schema, V2Int64.Ipc.field]

public theorem required (h : Required g) : V2Int64.Ipc.Record.RequiredSlots (signed g) := by
  intro i req x mem
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
  have := h i req v hv
  cases v <;> simp_all

public theorem column_bits (i : Fin s.width) :
    let c := (columns (signed g))[i.val]'(by simp [columns])
    c.pieces = pieces (g.values i) ∧
      c.node = ⟨g.rowCount, (g.values i).countP Option.isNone⟩ := by
  let mask := fun x : Slot => (x.map UInt64.toInt64).map (fun _ => ())
  have valid : Option.isSome ∘ mask = Option.isSome := by funext x; cases x <;> rfl
  have nulls : Option.isNone ∘ mask = Option.isNone := by funext x; cases x <;> rfl
  have raw : (fun x : Option Int64 => (x.getD 0).toUInt64.toNat) ∘ Option.map UInt64.toInt64 =
      (fun x : Slot => (x.getD 0).toNat) := by funext x; cases x <;> rfl
  have bits : ((columns (signed g))[i.val]'(by simp [columns])).bits = (g.values i).map mask := by
    simp only [columns, List.getElem_ofFn, Column.bits, signed, List.map_map, Function.comp_def, mask]
  dsimp only
  rw [Column.pieces, Column.node, bits]
  simp only [columns, List.getElem_ofFn, signed, pieces, Arrow.Writer.emitBitmap, List.map_map, valid,
    List.countP_map, nulls, raw, List.length_map, g.length_eq, and_self]

public theorem slot_bits (xs : List Slot) (i : Nat) (hi : i < xs.length) :
    Arrow.Body.validAt (Arrow.Writer.emitBitmap xs) i = some xs[i].isSome ∧
      (Arrow.Writer.emitWords 8 (xs.map fun x => (x.getD 0).toNat)).readLE (8 * i) 8 =
        some (xs[i].getD 0).toNat := by
  refine ⟨Arrow.Writer.emitBitmap_valid _ _ hi, ?_⟩
  rw [Arrow.Writer.readLE_emitWords _ _ _ (by simpa using hi), List.getElem_map,
    Nat.mod_eq_of_lt (show (xs[i].getD 0).toNat < 256^8 from UInt64.toNat_lt _)]

public theorem packed_exact :
    let cs := columns (signed g)
    let r := record g.rowCount cs
    Arrow.Writer.PackedWire r.body.toList 0 (cs.flatMap Column.pieces) r.metadata.buffers := by
  apply Arrow.Writer.packBuffers_exact
  intro b mem
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp mem
  simp only [Column.pieces, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact Arrow.Writer.emitWords_wf _ _

private def asCell (x : Slot) := (x.map UInt64.toInt64).map Value.int64

private theorem physical_rows :
    (V2Int64.Ipc.batch (signed g)).rows = (observe g).map (List.map asCell) := by
  simp only [V2Int64.Ipc.batch, V2Int64.Ipc.row, signed, observe, AlignedColumns.toRows,
    List.map_ofFn, Function.comp_def, List.get_eq_getElem, List.getElem_map, Fin.val_cast, asCell]
  rfl

private theorem undo {α β : Type} (f : α → β) (back : β → Except Failure α)
    (inv : ∀ x, back (f x) = .ok x) (xs : List α) : (xs.map f).mapM back = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, inv, ih, bind, Except.bind, pure, Except.pure]

public theorem recover_rows :
    (V2Int64.Ipc.batch (signed g)).rows.mapM (List.mapM recover) = .ok (observe g) := by
  rw [physical_rows]
  exact undo _ _ (undo asCell recover (by intro x; cases x <;> rfl)) _

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record
