module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.Defs
import Silmaril.Formats.Feather.V1.Physical.Temporal.Thms
import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Mathlib.Data.List.Basic

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy

open Silmaril.Formats.Feather
open Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy
open V1.Physical (PhysicalColumn)
open V2.Temporal.Time (TimeUnit)
open V2.Temporal.Time.Mixed (Field Raw)

public theorem inRange_iff (u : TimeUnit) (xs : List (Option Int32)) :
    inRange u xs = true ↔ V2.Temporal.Time.Valid u (ticks xs) := by
  simp only [inRange, List.all_eq_true, ticks, V2.Temporal.Time.Valid, List.mem_map]
  constructor
  · rintro all x ⟨v, hv, eq⟩
    cases v with
    | none => cases eq
    | some y => cases Option.some.inj eq; exact of_decide_eq_true (all _ hv)
  · intro all v hv
    cases v with
    | none => rfl
    | some y => exact decide_eq_true (all _ ⟨_, hv, rfl⟩)

variable {input : KBytes} {framing : V1.LegacyFraming input} {table : V1.Table}
  {cells : List V1.Physical.Cells} {cols : List PhysicalColumn}

public theorem time_at (w : V1.Physical.Wire framing table cells cols)
    (i : Fin table.columns.length) {code : Nat}
    (tag : cells[i.val]?.map V1.Physical.Cells.kind = some (.temporal (.time code))) :
    let c := table.columns[i]
    let xs := words input c.values table.numRows
    V1.Physical.readFile framing = .ok cols ∧
      ∃ u : TimeUnit, (u = .second ∨ u = .millisecond) ∧ u.code = code ∧
        ∃ col, cols[i.val]? = some col ∧ Binds col (⟨c.name, .time u⟩, .time u (ticks xs)) := by
  obtain ⟨read, _, _, all⟩ := V1.Physical.readFile_ordered w
  obtain ⟨t, atCell, pos, _, _, temporal⟩ := all i.val i.isLt
  rw [atCell] at tag
  obtain ⟨ty, written, _, raw, rawEq, len, _, slots⟩ := temporal (.time code) (Option.some.inj tag)
  change table.columns[i.val].values.type = .int32 at ty
  have bound : code ≤ 1 := of_decide_eq_true written
  obtain ⟨u, small, rfl⟩ : ∃ u : TimeUnit, (u = .second ∨ u = .millisecond) ∧ u.code = code := by
    rcases (show code = 0 ∨ code = 1 by omega) with rfl | rfl
    · exact ⟨.second, .inl rfl, rfl⟩
    · exact ⟨.millisecond, .inr rfl, rfl⟩
  have eq : raw = (words input table.columns[i.val].values table.numRows).map
      (Option.map V1.Fixed.Scalar.int32) := by
    apply List.ext_getElem (by simp [words, len])
    intro j hj _
    have h := (slots j (len ▸ hj)).2.2
    rw [List.getElem?_eq_getElem hj] at h
    rw [Option.some.inj h]
    simp only [words, List.getElem_map, List.getElem_ofFn]
    split <;> rfl
  rw [ty, rawEq, eq] at pos
  exact ⟨read, u, small, rfl, _, pos, .time small⟩

private theorem shape {n : Nat} {c : PhysicalColumn} {p : Field × Raw}
    (h : Binds c p) (len : (Ordered.payload c.cells).length = n) : Fits n p.1 p.2 := by
  cases h with
  | time _ => exact ⟨_, ite_eq_left rfl, (List.length_map ..).trans ((List.length_map ..).symm.trans len)⟩
  | day | int32 | utf8 => exact ⟨_, rfl, (List.length_map ..).symm.trans len⟩
  | timestamp => exact ⟨_, rfl, (List.length_map ..).trans ((List.length_map ..).symm.trans len)⟩

public theorem shapes {n : Nat} {ps : List (Field × Raw)} (h : List.Forall₂ Binds cols ps)
    (len : Ordered.Aligned n cols) : List.Forall₂ (Fits n) (ps.map Prod.fst) (ps.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (shape h (len _ (.head _))) (ih fun c mem => len c (.tail _ mem))

private theorem unique {c d : PhysicalColumn} {p q : Field × Raw}
    (a : Binds c p) (b : Binds d q) (eq : c = d) : p = q := by
  have code : Function.Injective Silmaril.Formats.Arrow.SchemaReader.TimestampUnit.code := by
    intro u v e
    cases u <;> cases v <;> cases e <;> rfl
  have small : Function.Injective V1.Fixed.Scalar.int32 := fun _ _ e => V1.Fixed.Scalar.int32.inj e
  have wide : Function.Injective V1.Fixed.Scalar.int64 := fun _ _ e => V1.Fixed.Scalar.int64.inj e
  have text : Function.Injective String.toByteArray := fun _ _ e => String.toByteArray_inj.mp e
  cases a <;> cases b <;> simp [Date32.column] at eq
  case time.time => rw [eq.1, code eq.2.1, (Option.map_injective small).list_map eq.2.2]
  case day.day | int32.int32 => rw [eq.1, (Option.map_injective small).list_map eq.2]
  case utf8.utf8 => rw [eq.1, (Option.map_injective text).list_map eq.2]
  case timestamp.timestamp a _ _ _ _ b =>
    rw [eq.1, code eq.2.1.1, (Option.map_injective wide).list_map eq.2.2]
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp_all

public theorem bindings_unique {ps qs : List (Field × Raw)}
    (a : List.Forall₂ Binds cols ps) (b : List.Forall₂ Binds cols qs) : ps = qs := by
  induction a generalizing qs with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons g gs => rw [unique h g rfl, ih gs]

public theorem checked_at (w : V1.Physical.Wire framing table cells cols)
    {ps : List (Field × Raw)} (bind : List.Forall₂ Binds cols ps) (valid : (batch table.numRows ps).valid)
    (i : Fin table.columns.length) {code : Nat}
    (tag : cells[i.val]?.map V1.Physical.Cells.kind = some (.temporal (.time code))) :
    let c := table.columns[i]
    let xs := words input c.values table.numRows
    ∃ u : TimeUnit, (u = .second ∨ u = .millisecond) ∧ u.code = code ∧
      ps[i.val]? = some (⟨c.name, .time u⟩, .time u (ticks xs)) ∧ inRange u xs = true := by
  obtain ⟨_, u, small, codeEq, col, pos, h⟩ := time_at w i tag
  have hc : i.val < cols.length := (List.getElem?_eq_some_iff.mp pos).1
  have hp := hc.trans_eq bind.length_eq
  have eq := unique (bind.get hc hp) h (Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans pos))
  change ps[i.val] = _ at eq
  have mem := List.mem_map_of_mem (f := Prod.snd) (List.getElem_mem hp)
  rw [eq] at mem
  exact ⟨u, small, codeEq, (List.getElem?_eq_getElem hp).trans (congrArg some eq),
    (inRange_iff u _).mpr (valid _ mem)⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy
