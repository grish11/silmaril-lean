module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Formats.Feather.V2.Temporal.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal

open Silmaril.Formats Silmaril.Formats.Feather Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal
open Silmaril.Formats.Arrow.MixedFlat.Timestamp (Field Kind Column Batch Stream)
open V1.Physical (PhysicalColumn)

theorem annotation_roundtrip (m : ColumnarTimestamp.Arrow.Metadata)
    (zone : m.timezone = none ∨ m.timezone = some "UTC") :
    TimeSeriesTimestamp.FeatherV1.toArrowMetadata (annotation m) = .ok m := by
  rcases m with ⟨unit, tz⟩
  change tz = none ∨ tz = some "UTC" at zone
  rcases zone with rfl | rfl <;> cases unit <;> rfl

private theorem logical_inj (k : Kind) : Function.Injective (logical k) := by
  intro xs ys eq
  cases k with
  | int32 => exact Column.int32.inj eq
  | utf8 => exact Column.utf8.inj eq
  | timestamp _ =>
    have inj : Function.Injective Int64.toInt := fun _ _ e => Int64.toInt_inj.mp e
    exact (Option.map_injective inj).list_map (Column.timestamp.inj eq)

theorem physical_inj (name : String) (k : Kind) : Function.Injective (physical name k) := by
  intro xs ys eq
  have cells := congrArg PhysicalColumn.cells eq
  cases k with
  | int32 =>
    have inj : Function.Injective V1.Fixed.Scalar.int32 := fun _ _ e => V1.Fixed.Scalar.int32.inj e
    exact (Option.map_injective inj).list_map (V1.Physical.Cells.fixed.inj cells)
  | utf8 =>
    have inj : Function.Injective String.toByteArray := fun _ _ e => String.toByteArray_inj.mp e
    exact (Option.map_injective inj).list_map (V1.Physical.Cells.variable.inj cells)
  | timestamp _ =>
    have inj : Function.Injective V1.Fixed.Scalar.int64 := fun _ _ e => V1.Fixed.Scalar.int64.inj e
    exact (Option.map_injective inj).list_map (V1.Physical.Cells.temporal.inj cells).2

private theorem lists_unique {α β : Type} {R : α → β → Prop}
    (unique : ∀ a b c, R a b → R a c → b = c)
    {as : List α} {bs cs : List β} (h : List.Forall₂ R as bs) (g : List.Forall₂ R as cs) :
    bs = cs := by
  induction h generalizing cs with
  | nil => cases g; rfl
  | cons head _ ih =>
    cases g with | cons other rest => rw [unique _ _ _ head other, ih rest]

private theorem columns_unique {t : Stream} {cs ds : List PhysicalColumn}
    (h : Columns t cs) (g : Columns t ds) : cs = ds := by
  apply lists_unique _ h g
  rintro p c d ⟨_, xs, hx, rfl⟩ ⟨_, ys, hy, rfl⟩
  have eq : xs = ys := lists_unique (fun _ _ _ a b =>
    logical_inj _ (Option.some.inj (a.1.symm.trans b.1))) hx hy
  rw [eq]

private theorem pieces_length {k : Kind} {i : Nat} {bs : List Batch} {xs : List (List (Option (Slot k)))}
    (h : List.Forall₂ (Piece k i) bs xs) : xs.flatten.length = (bs.map Batch.rowCount).sum := by
  induction h with
  | nil => rfl
  | cons piece _ ih => simp [piece.2, ih]

theorem aligned {t : Stream} {cs : List PhysicalColumn} (cols : Columns t cs) :
    Ordered.Aligned (rowCount t) cs := by
  intro c mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have w := cols.get (cols.length_eq.symm ▸ hi) hi
  obtain ⟨_, parts, h, eq⟩ := w
  change cs[i] = _ at eq
  rw [eq]
  have length (name : String) (k : Kind) (xs : List (Option (Slot k))) :
      (Ordered.payload (physical name k xs).cells).length = xs.length := by
    cases k <;> exact List.length_map ..
  exact (length ..).trans (pieces_length h)

theorem represents_iff {t : Stream} {n : Nat} {cs : List PhysicalColumn}
    (h : Ordered.Aligned n cs) :
    Represents t (Ordered.ofColumns n cs h) ↔ n = rowCount t ∧ Columns t cs := by
  constructor
  · rintro ⟨ds, cols, aligned, eq⟩
    obtain ⟨rfl, rfl⟩ := (Ordered.ofColumns_inj h aligned).mp eq
    exact ⟨rfl, cols⟩
  · rintro ⟨rfl, cols⟩
    exact ⟨cs, cols, h, rfl⟩

private theorem represents_unique {t : Stream} {x y : Ordered.Observation}
    (h : Represents t x) (g : Represents t y) : x = y := by
  obtain ⟨cs, hc, _, rfl⟩ := h
  obtain ⟨ds, hd, _, rfl⟩ := g
  cases columns_unique hc hd
  rfl

-- Hidden words at null positions do not constrain the observable payload.
private theorem signed_slots {b : Arrow.TimestampBatch.Binding} {bitmap : KBytes}
    (words : List Int64) (start : Nat) {slots : Arrow.TimestampBatch.Column b}
    (bits : List.Forall₂ (Arrow.TimestampBatch.SlotWire bitmap)
      ((words.map b.metadata.decode).zipIdx start) slots) :
    ∃ xs : List (Option Int64),
      Arrow.TimestampBatch.Writer.tickCounts slots = xs.map (Option.map Int64.toInt) := by
  induction words generalizing start slots with
  | nil => cases bits; exact ⟨[], rfl⟩
  | cons word rest ih =>
    cases bits with
    | cons bit tail =>
      obtain ⟨valid, _, rfl⟩ := bit
      obtain ⟨xs, eq⟩ := ih (start + 1) tail
      refine ⟨(if valid then some word else none) :: xs, ?_⟩
      cases valid <;> exact congrArg (_ :: ·) eq

private theorem typed_columns {body : KBytes} {rows : Nat} {fields : List Field}
    {groups : List (Arrow.MixedFlat.Group rows)} {cols : List Column}
    (w : V2.Temporal.ColumnsWire body fields groups cols) :
    List.Forall₂ (fun f c => ∃ xs, c = logical f.kind xs) fields cols := by
  induction w with
  | nil => exact .nil
  | @cons f _ g _ c _ head _ ih =>
    refine .cons ?_ ih
    rcases f with ⟨name, nullable, kind⟩
    cases kind <;> cases c <;> try contradiction
    case int32.int32 xs => exact ⟨xs, rfl⟩
    case utf8.utf8 xs => exact ⟨xs, rfl⟩
    case timestamp.timestamp =>
      obtain ⟨_, _, _, _, ⟨ticks⟩⟩ := head
      obtain ⟨xs, eq⟩ := signed_slots ticks.words 0 ticks.bits
      exact ⟨xs, congrArg Column.timestamp (ticks.observed.trans eq)⟩

private theorem piece_exists {limits : Arrow.ObservationLimits} {input : KBytes} {t : Stream}
    (w : V2.Temporal.WholeWire limits input t) {b : Batch} (mem : b ∈ t.batches)
    (i : Nat) (hi : i < t.fields.length) : ∃ xs, Piece (t.fields[i]'hi).kind i b xs := by
  have shape := V2.Temporal.shape ⟨w⟩ mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨rec⟩ := w.records.get (w.records.length_eq.symm ▸ hj) hj
  have typed := typed_columns rec.columns
  have hc : i < t.batches[j].columns.length := shape.length_eq ▸ hi
  obtain ⟨xs, val⟩ := typed.get hi hc
  have size := shape.get hi hc
  erw [val] at size
  refine ⟨xs, (List.getElem?_eq_getElem hc).trans (congrArg some val), ?_⟩
  have length (f : Field) (ys : List (Option (Slot f.kind))) (n : Nat)
      (h : V2.Temporal.ColumnShape n f (logical f.kind ys)) : ys.length = n := by
    rcases f with ⟨name, nullable, kind⟩
    cases kind with
    | int32 | utf8 => exact h
    | timestamp _ => exact (List.length_map ..).symm.trans h
  exact length _ _ _ size

private theorem collect {α β : Type} {R : α → β → Prop} (as : List α)
    (h : ∀ a ∈ as, ∃ b, R a b) : ∃ bs, List.Forall₂ R as bs := by
  induction as with
  | nil => exact ⟨[], .nil⟩
  | cons a as ih =>
    obtain ⟨b, head⟩ := h a (by simp)
    obtain ⟨bs, tail⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, .cons head tail⟩

private theorem supported {source : Arrow.SchemaReader.Field} {f : Field}
    (h : V2.Temporal.FieldWire source f) (nullable : f.nullable = true) : Supported f := by
  refine ⟨nullable, ?_⟩
  cases h with
  | int32 | utf8 => trivial
  | timestamp zone => exact zone

theorem representable {limits : Arrow.ObservationLimits} {input : KBytes} {t : Stream}
    (w : V2.Temporal.WholeWire limits input t) :
    (∃! obs, Represents t obs) ↔ ∀ f ∈ t.fields, f.nullable = true := by
  constructor
  · rintro ⟨_, ⟨cs, cols, _⟩, _⟩ f mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have hz : i < t.fields.zipIdx.length := by simpa using hi
    have atPos := cols.get hz (cols.length_eq ▸ hz)
    simpa using atPos.1.1
  · intro nullable
    have all : ∃ cs, Columns t cs := by
      apply collect
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      rw [List.getElem_zipIdx, Nat.zero_add]
      have hf : i < t.fields.length := by simpa using hi
      have binding := w.fields.get (w.fields.length_eq.symm ▸ hf) hf
      have ok := supported binding (nullable _ (List.get_mem ..))
      obtain ⟨parts, h⟩ := collect t.batches (fun b mem => piece_exists w mem i hf)
      exact ⟨_, ok, parts, h, rfl⟩
    obtain ⟨cs, cols⟩ := all
    let obs := Ordered.ofColumns (rowCount t) cs (aligned cols)
    have rep : Represents t obs := ⟨cs, cols, _, rfl⟩
    exact ⟨obs, rep, fun _ h => represents_unique h rep⟩

theorem agreement {a b : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List PhysicalColumn}
    {limits : Arrow.ObservationLimits} {t : Stream}
    (v1 : V1.Physical.Wire framing table cells cs) (v2 : V2.Temporal.WholeWire limits b t)
    (nullable : ∀ f ∈ t.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      V2.Temporal.Reads limits b t.fields v2.span.start 0 (16 + v2.schemaSize)
        v2.footer.blocks t.batches ∧
      ∃! y, Represents t y ∧ (x = y ↔ table.numRows = rowCount t ∧ Columns t cs) := by
  obtain ⟨point, _, _, read, _⟩ := Ordered.of_wire v1
  obtain ⟨y, rep, unique⟩ := (representable v2).mpr nullable
  refine ⟨point, read, (V2.Temporal.read_file v2).2.2.2.2, y, ⟨rep, ?_⟩, fun _ h => unique _ h.1⟩
  rw [← represents_iff (Ordered.wire_aligned v1)]
  exact ⟨fun eq => eq.symm ▸ rep, fun h => unique _ h⟩

theorem physical_eq_iff {f g : Field} (hf : Supported f) (hg : Supported g)
    (xs : List (Option (Slot f.kind))) (ys : List (Option (Slot g.kind))) :
    physical f.name f.kind xs = physical g.name g.kind ys ↔
      f = g ∧ logical f.kind xs = logical g.kind ys := by
  constructor
  · intro eq
    have fields : f = g := by
      obtain ⟨name, nullable, kind⟩ := f
      obtain ⟨other, flag, tag⟩ := g
      obtain ⟨rfl, left⟩ := hf
      obtain ⟨rfl, right⟩ := hg
      cases kind <;> cases tag <;> simp [physical] at eq
      case timestamp.timestamp a b =>
        have same := congrArg TimeSeriesTimestamp.FeatherV1.toArrowMetadata eq.2.1
        rw [annotation_roundtrip a left, annotation_roundtrip b right] at same
        cases Except.ok.inj same
        cases eq.1
        rfl
      all_goals cases eq.1; rfl
    subst g
    exact ⟨rfl, congrArg _ (physical_inj _ _ eq)⟩
  · rintro ⟨rfl, eq⟩
    rw [logical_inj _ eq]

theorem observations {t : Stream} {obs : Ordered.Observation} (rep : Represents t obs) :
    obs.rowCount = rowCount t ∧ obs.schema.width = t.fields.length ∧
      ∀ (i : Nat) (hi : i < t.fields.length), ∃ c,
        (Ordered.toColumns obs)[i]? = some c ∧ ColumnAt t.batches (t.fields[i], i) c := by
  obtain ⟨cs, cols, h, rfl⟩ := rep
  have size : cs.length = t.fields.length := by simpa using cols.length_eq.symm
  refine ⟨Ordered.rowCount_ofColumns h, size, ?_⟩
  rw [Ordered.toColumns_ofColumns]
  intro i hi
  have hc : i < cs.length := size.symm ▸ hi
  refine ⟨cs[i], List.getElem?_eq_getElem hc, ?_⟩
  simpa using cols.get (cols.length_eq.symm ▸ hc) hc

theorem unique {limits : Arrow.ObservationLimits} {input : KBytes} {t u : Stream}
    {x y : Ordered.Observation} (left : V2.Temporal.Rel limits input t)
    (right : V2.Temporal.Rel limits input u) (hx : Represents t x) (hy : Represents u y) : x = y := by
  cases V2.Temporal.unique left right
  exact represents_unique hx hy

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal
