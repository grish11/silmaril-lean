module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Defs
import all Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Agreement

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay

open Silmaril.Formats Silmaril.Formats.Feather Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal (Slot Piece logical physical rowCount)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
open Arrow.MixedFlat.Timestamp (Batch Stream Kind Field)
open V1.Physical (PhysicalColumn)

variable {bs : List Batch} {i : Nat} {src : Arrow.SchemaReader.Field} {c d : PhysicalColumn}

private theorem pieces_unique {k : Kind} {xs ys : List (List (Option (Slot k)))}
    (x : List.Forall₂ (Piece k i) bs xs) (y : List.Forall₂ (Piece k i) bs ys) : xs = ys :=
  lists_unique (fun _ _ _ a b => logical_inj _ (Option.some.inj (a.1.symm.trans b.1))) x y

private theorem column_unique (a : ColumnAt bs i src c) (b : ColumnAt bs i src d) : c = d := by
  cases a with
  | mixed p x =>
    cases b with
    | day => cases p
    | mixed q y =>
      have bound {f g : Field} (p : V2.Temporal.FieldWire src f) (q : V2.Temporal.FieldWire src g) :
          f = g := by cases p <;> cases q <;> rfl
      cases bound p q
      obtain ⟨_, xs, hx, rfl⟩ := x
      obtain ⟨_, ys, hy, rfl⟩ := y
      rw [pieces_unique hx hy]
  | day _ hx =>
    cases b with
    | mixed p _ => cases p
    | day _ hy => rw [pieces_unique hx hy]

private theorem nullable (h : ColumnAt bs i src c) : src.nullable = true := by
  cases h with
  | day => rfl
  | mixed bind col => cases bind <;> exact col.1.1

private theorem height (h : ColumnAt bs i src c) :
    (Ordered.payload c.cells).length = (bs.map Batch.rowCount).sum := by
  cases h with
  | day _ pieces => exact (List.length_map ..).trans (pieces_length pieces)
  | mixed _ col =>
    obtain ⟨_, xs, pieces, rfl⟩ := col
    have len (name : String) (k : Kind) (slots : List (Option (Slot k))) :
        (Ordered.payload (physical name k slots).cells).length = slots.length := by
      cases k <;> exact List.length_map ..
    exact (len ..).trans (pieces_length pieces)

variable {schema : Arrow.SchemaReader.Schema} {storage : Stream}

public theorem aligned {cs : List PhysicalColumn} (cols : Columns schema storage cs) :
    Ordered.Aligned (rowCount storage) cs := by
  intro c mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  exact height (cols.2.get (cols.2.length_eq.symm ▸ hj) hj)

public theorem represents_unique {x y : Ordered.Observation}
    (a : Represents schema storage x) (b : Represents schema storage y) : x = y := by
  obtain ⟨cs, hc, _, rfl⟩ := a
  obtain ⟨ds, hd, _, rfl⟩ := b
  have same : cs = ds := by
    apply lists_unique _ hc.2 hd.2
    exact fun _ _ _ u v => column_unique u v
  cases same
  rfl

public theorem observations {obs : Ordered.Observation} (h : Represents schema storage obs) :
    obs.rowCount = rowCount storage ∧ obs.schema.width = schema.fields.length ∧
      ∀ (i : Nat) (hi : i < schema.fields.length), ∃ c,
        (Ordered.toColumns obs)[i]? = some c ∧ ColumnAt storage.batches i schema.fields[i] c := by
  obtain ⟨cs, ⟨_, cols⟩, aligned, rfl⟩ := h
  have width : cs.length = schema.fields.length := by simpa using cols.length_eq.symm
  refine ⟨Ordered.rowCount_ofColumns aligned, width, ?_⟩
  rw [Ordered.toColumns_ofColumns]
  intro i hi
  have hc := width.symm ▸ hi
  refine ⟨cs[i], List.getElem?_eq_getElem hc, ?_⟩
  simpa using cols.get (cols.length_eq.symm ▸ hc) hc

public theorem all_nullable {obs : Ordered.Observation} (h : Represents schema storage obs) :
    ∀ f ∈ schema.fields, f.nullable = true := by
  intro f mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, _, col⟩ := (observations h).2.2 i hi
  exact nullable col

public theorem represents_iff {n : Nat} {cs : List PhysicalColumn} (h : Ordered.Aligned n cs) :
    Represents schema storage (Ordered.ofColumns n cs h) ↔ n = rowCount storage ∧ Columns schema storage cs := by
  constructor
  · rintro ⟨ds, cols, aligned, eq⟩
    obtain ⟨rfl, rfl⟩ := (Ordered.ofColumns_inj h aligned).mp eq
    exact ⟨rfl, cols⟩
  · rintro ⟨rfl, cols⟩
    exact ⟨cs, cols, h, rfl⟩

-- The timestamp binding preserves all four IPC units.
private theorem source_eq {f g : Field} {a b : Arrow.SchemaReader.Field}
    (p : V2.Temporal.FieldWire a f) (q : V2.Temporal.FieldWire b g) (eq : f = g) : a = b := by
  have units : Function.Injective Arrow.TimestampBatch.tickUnit := by
    intro u v h
    cases u <;> cases v <;> first | rfl | contradiction
  cases p <;> cases q <;> simp [units.eq_iff] at eq ⊢ <;> exact eq

private theorem disjoint (name other : String) (xs : Date32.Days) (k : Kind)
    (ys : List (Option (Slot k))) : Date32.column name xs ≠ physical other k ys := by
  cases k <;> simp [Date32.column, physical]

private theorem descriptor {other : Arrow.SchemaReader.Field} {bs' : List Batch} {j : Nat}
    (a : ColumnAt bs i src c) (b : ColumnAt bs' j other d) (eq : c = d) : src = other := by
  cases a with
  | mixed p x =>
    obtain ⟨hf, xs, _, rfl⟩ := x
    cases b with
    | day => exact (disjoint _ _ _ _ _ eq.symm).elim
    | mixed q y =>
      obtain ⟨hg, ys, _, rfl⟩ := y
      exact source_eq p q ((physical_eq_iff hf hg _ _).mp eq).1
  | day =>
    cases b with
    | mixed _ y =>
      obtain ⟨_, ys, _, rfl⟩ := y
      exact (disjoint _ _ _ _ _ eq).elim
    | day =>
      have names := congrArg PhysicalColumn.name eq
      simpa [Date32.column] using names

public theorem fields_eq {other : Arrow.SchemaReader.Schema} {more : Stream} {obs : Ordered.Observation}
    (a : Represents schema storage obs) (b : Represents other more obs) :
    schema.fields = other.fields := by
  obtain ⟨_, left, cols⟩ := observations a
  obtain ⟨_, right, moreCols⟩ := observations b
  refine List.ext_getElem (left.symm.trans right) ?_
  intro i hi hj
  obtain ⟨_, eq, x⟩ := cols i hi
  obtain ⟨_, eq', y⟩ := moreCols i hj
  exact descriptor x y (Option.some.inj (eq.symm.trans eq'))

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
