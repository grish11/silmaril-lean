module

public import Silmaril.Formats.Feather.Lattice.Lossless.Primitive.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
import Silmaril.Formats.Feather.V1.Binary.Thms
import Silmaril.Formats.Feather.V2.Complete.Thms
import Silmaril.Formats.Feather.V2.Mixed.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Primitive

open Silmaril.Formats Silmaril.Formats.Feather Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.Lattice.Lossless Silmaril.Formats.Feather.Lattice.Lossless.Primitive
open Silmaril.Relational (kbytesOctets)
open Physical (PhysicalColumn Cells)

private theorem int_column {input : KBytes} {n start : Nat} {c : V1.Column}
    {raw : List (Option Fixed.Scalar)} (w : Fixed.ColumnWire input n start c raw)
    (ty : c.values.type = .int32) :
    ∃ xs : List (Option Int32), xs.length = n ∧ raw = xs.map (Option.map Fixed.Scalar.int32) ∧
      Plain.ColumnWire input n start c (xs.map (Option.map Arrow.Value.int32)) := by
  let slot (i : Nat) := if Plain.validAt input c.values start i then
    some (Int32.ofNat (Fixed.wordAt input c.values start i)) else none
  refine ⟨(List.range n).map slot, by simp, ?_, ?_⟩
  · rw [w.cells, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Fixed.cellAt, ty, Fixed.scalarOf, slot]
  refine ⟨by simp [ty, Plain.admitted], w.encoding, w.length, w.offset, w.aligned,
    w.totalBytes, by simp [ty], ?_, w.nullCount⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Plain.cellAt, ty, Plain.int32Cell, slot, Fixed.wordAt, Plain.intWidth]

private theorem utf8_wire {input : KBytes} {n start : Nat} {c : V1.Column}
    {raw : List (Option ByteArray)} (w : Binary.ColumnWire input n start c raw)
    (ty : c.values.type = .utf8) : Plain.Utf8Wire input c.values start := by
  have width : Binary.offsetWidth c.values.type = 4 := by rw [ty]; rfl
  have off (i : Nat) : Binary.offsetAt input c.values start i = Plain.offsetAt input c.values start i := by
    simp [Binary.offsetAt, Plain.offsetAt, width]
  obtain ⟨first, signed, mono⟩ := w.offsets
  simp only [off, width, Nat.reduceMul, Nat.reduceSub] at first signed mono
  refine ⟨first, signed, mono, ?_⟩
  have text := w.text (by rw [ty]; rfl)
  simpa only [Binary.bytesAt, off, width, Plain.utf8Text, Plain.dataStartOf] using text

private theorem reencode (bs : ByteArray) (valid : (String.fromUTF8? bs).isSome = true) :
    (String.fromUTF8? bs).map String.toByteArray = some bs := by
  unfold String.fromUTF8? at valid ⊢
  split <;> simp_all

private theorem text_column {input : KBytes} {n start : Nat} {c : V1.Column}
    {raw : List (Option ByteArray)} (w : Binary.ColumnWire input n start c raw)
    (ty : c.values.type = .utf8) :
    ∃ xs : List (Option String), xs.length = n ∧ raw = xs.map (Option.map String.toByteArray) ∧
      Plain.ColumnWire input n start c (xs.map (Option.map Arrow.Value.utf8)) := by
  let slot (i : Nat) := (Binary.cellAt input c.values start i).bind String.fromUTF8?
  refine ⟨(List.range n).map slot, by simp, ?_, ?_⟩
  · rw [w.cells, List.map_map]
    apply List.map_congr_left
    intro i mem
    have lt : i < c.values.length := by simpa [w.length] using mem
    by_cases valid : Plain.validAt input c.values start i = true
    · have ok := w.text (by rw [ty]; rfl) i lt valid
      simp [slot, Binary.cellAt, valid, reencode _ ok]
    · simp [slot, Binary.cellAt, valid]
  refine ⟨by simp [ty, Plain.admitted], w.encoding, w.length, w.offset, w.aligned,
    w.totalBytes, fun _ => utf8_wire w ty, ?_, w.nullCount⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  rw [Binary.utf8_adapter ty]
  simp only [Function.comp_apply, slot]
  cases Binary.cellAt input c.values start i <;> rfl

private theorem lift_layout {input : KBytes} {n start stop : Nat}
    {cs : List V1.Column} {tags : List Cells}
    (layout : Physical.ColumnsWire input n start cs tags stop)
    (ok : Supported (Physical.physical cs tags)) :
    let kinds := tags.map Cells.kind
    let fields := (cs.zip kinds).map (fun p => Category.fieldOf p.1 p.2)
    ∃ vs, Category.ColumnsWire input n start cs kinds vs stop ∧
      Columns n (Physical.physical cs tags) fields vs := by
  induction layout with
  | nil => exact ⟨[], .nil _, .nil⟩
  | @cons start stop c cs tag tags head tail ih =>
    have first : tag.kind = .plain ∧ Plain.admitted c.values.type = true :=
      ok ⟨c.name, c.values.type, tag⟩ (.head _)
    obtain ⟨vs, tailWire, aligned⟩ := ih (fun col mem => ok col (.tail _ mem))
    cases head with
    | temporal _ _ _ | category _ => cases first.1
    | fixed w =>
      have ty : c.values.type = .int32 := by
        have fixed := w.fixed
        cases eq : c.values.type <;> simp [eq, Plain.admitted, Fixed.fixedWidth] at first fixed ⊢
      obtain ⟨xs, len, eq, plain⟩ := int_column w ty
      refine ⟨_, .cons (kind := .plain) plain tailWire, ?_⟩
      simpa [Physical.physical, Cells.kind, Category.fieldOf, Plain.fieldOf, Plain.fieldType, ty, eq]
        using Columns.int32 c.name xs len aligned
    | «variable» w =>
      have ty : c.values.type = .utf8 := by
        have variableType := w.variableType
        cases eq : c.values.type <;>
          simp [eq, Plain.admitted, Binary.variableWidth, Binary.offsetWidth] at first variableType ⊢
      obtain ⟨xs, len, eq, plain⟩ := text_column w ty
      refine ⟨_, .cons (kind := .plain) plain tailWire, ?_⟩
      simpa [Physical.physical, Cells.kind, Category.fieldOf, Plain.fieldOf, Plain.fieldType, ty, eq]
        using Columns.utf8 c.name xs len aligned

theorem of_wire {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    (ok : Supported cols) :
    let scan := Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)
    let kinds := cells.map Cells.kind
    Ordered.relation (kbytesOctets input) scan ∧
      ∃ flat vs, Columns table.numRows cols flat.fields vs ∧
        Category.Wire framing table kinds vs flat ∧ Agrees scan flat ∧
        Lattice.V1Point input flat ∧ Category.readFile framing = .ok (table, kinds, flat) := by
  obtain ⟨vs, layout, agree⟩ := lift_layout wire.layout (wire.observed ▸ ok)
  rw [← wire.observed] at agree
  let fields := (table.columns.zip (cells.map Cells.kind)).map fun p => Category.fieldOf p.1 p.2
  let flat : V2.FlatTable := ⟨fields, Arrow.Body.rowsOfColumns table.numRows vs⟩
  have categorical : Category.Wire framing table (cells.map Cells.kind) vs flat :=
    ⟨wire.metadata, wire.headerPadding, layout, rfl, rfl⟩
  refine ⟨(Ordered.of_wire wire).1, flat, vs, agree, categorical, ?_,
    ⟨_, _, _, _, categorical⟩, Category.readFile_complete categorical⟩
  unfold Agrees
  rw [Ordered.rowCount_ofColumns, Ordered.toColumns_ofColumns]
  exact ⟨vs, agree, rfl⟩

private theorem mapped {α β : Type} {xs ys : List (Option α)} {f : α → β}
    (inj : Function.Injective f) : xs.map (Option.map f) = ys.map (Option.map f) ↔ xs = ys :=
  List.map_inj_right (fun _ _ eq => Option.map_injective inj eq)

private theorem paired {n : Nat} {cs ds : List PhysicalColumn} {fs gs : List Arrow.Field}
    {vs ws : List Arrow.Column} (x : Columns n cs fs vs) (y : Columns n ds gs ws) :
    cs = ds ↔ fs = gs ∧ vs = ws := by
  have scalar : Function.Injective Fixed.Scalar.int32 := fun _ _ eq => Fixed.Scalar.int32.inj eq
  have bytes : Function.Injective String.toByteArray := fun _ _ eq => String.toByteArray_inj.mp eq
  have ints : Function.Injective Arrow.Value.int32 := fun _ _ eq => Arrow.Value.int32.inj eq
  have text : Function.Injective Arrow.Value.utf8 := fun _ _ eq => Arrow.Value.utf8.inj eq
  induction x generalizing ds gs ws with
  | nil => cases y <;> simp
  | int32 name xs len rest ih | utf8 name xs len rest ih =>
    cases y with
    | nil => simp
    | int32 _ _ _ other | utf8 _ _ _ other =>
      simp [mapped scalar, mapped bytes, mapped ints, mapped text, ih other, and_left_comm, and_comm, and_assoc]

private theorem cols_shape {n : Nat} {cs : List PhysicalColumn} {fs : List Arrow.Field}
    {vs : List Arrow.Column} (x : Columns n cs fs vs) :
    Supported cs ∧ fs.length = cs.length ∧ vs.length = fs.length ∧ ∀ v ∈ vs, v.length = n := by
  induction x with
  | nil => simp [Supported]
  | int32 name xs len rest ih | utf8 name xs len rest ih =>
    obtain ⟨ok, width, count, lengths⟩ := ih
    simp only [Supported] at ok
    simp [Supported, Cells.kind, Plain.admitted, width, count, len]
    exact ⟨ok, lengths⟩

private theorem matrix {n : Nat} {vs : List Arrow.Column} (aligned : ∀ v ∈ vs, v.length = n) :
    let rs := Arrow.Body.rowsOfColumns n vs
    rs.length = n ∧ ∀ r (hr : r < rs.length),
      rs[r].length = vs.length ∧ ∀ i (hi : i < vs.length), rs[r][i]? = vs[i][r]? := by
  induction vs with
  | nil => simp [Arrow.Body.rowsOfColumns]
  | cons v vs ih =>
    obtain ⟨count, atRow⟩ := ih fun x h => aligned x (.tail v h)
    have len := aligned v (by simp)
    let rs := Arrow.Body.rowsOfColumns n vs
    change (List.zipWith List.cons v rs).length = n ∧ _
    refine ⟨by simp [len, rs, count], ?_⟩
    intro r hr
    change r < (List.zipWith List.cons v rs).length at hr
    have lt : r < n := by simpa [len, rs, count] using hr
    obtain ⟨width, here⟩ := atRow r (by omega)
    simp only [show Arrow.Body.rowsOfColumns n (v :: vs) = List.zipWith List.cons v rs from rfl,
      List.getElem_zipWith, List.length_cons]
    refine ⟨congrArg Nat.succ width, ?_⟩
    intro i hi
    cases i with
    | zero => simp [show r < v.length by omega]
    | succ i => exact here i (by omega)

theorem agrees_shape {scan : Ordered.Observation} {flat : V2.FlatTable} (h : Agrees scan flat) :
    Supported (Ordered.toColumns scan) ∧ flat.fields.length = scan.schema.width ∧
      flat.rows.length = scan.rowCount ∧
      ∃ vs, Columns scan.rowCount (Ordered.toColumns scan) flat.fields vs ∧
        vs.length = flat.fields.length ∧
        ∀ r (hr : r < flat.rows.length),
          flat.rows[r].length = flat.fields.length ∧
            ∀ i (hi : i < vs.length), flat.rows[r][i]? = vs[i][r]? := by
  obtain ⟨vs, cols, rows⟩ := h
  obtain ⟨ok, width, count, aligned⟩ := cols_shape cols
  obtain ⟨num, atRow⟩ := matrix aligned
  refine ⟨ok, by simpa [Ordered.toColumns] using width, by rw [rows, num], vs, cols, count, ?_⟩
  rw [rows, ← count]
  exact atRow

private theorem matrix_inj {n : Nat} {vs ws : List Arrow.Column}
    (hv : ∀ v ∈ vs, v.length = n) (hw : ∀ w ∈ ws, w.length = n)
    (width : vs.length = ws.length)
    (eq : Arrow.Body.rowsOfColumns n vs = Arrow.Body.rowsOfColumns n ws) : vs = ws := by
  obtain ⟨num, left⟩ := matrix hv
  obtain ⟨_, right⟩ := matrix hw
  rw [← eq] at right
  apply List.ext_getElem width
  intro i hi hj
  have vl := hv _ (List.getElem_mem hi)
  have wl := hw _ (List.getElem_mem hj)
  apply List.ext_getElem (vl.trans wl.symm)
  intro r hr hs
  have lt : r < (Arrow.Body.rowsOfColumns n vs).length := by omega
  have slot := ((left r lt).2 i hi).symm.trans ((right r lt).2 i hj)
  simpa [hr, hs] using slot

theorem agrees_eq_iff {a b : Ordered.Observation} {x y : V2.FlatTable}
    (left : Agrees a x) (right : Agrees b y) :
    x = y ↔ a.rowCount = b.rowCount ∧ Ordered.toColumns a = Ordered.toColumns b := by
  have lx := (agrees_shape left).2.2.1
  have ly := (agrees_shape right).2.2.1
  obtain ⟨vs, cs, rs⟩ := left
  obtain ⟨ws, ds, ts⟩ := right
  constructor
  · rintro rfl
    have num := lx.symm.trans ly
    rw [← num] at ds ts
    obtain ⟨_, _, width, hv⟩ := cols_shape cs
    obtain ⟨_, _, width', hw⟩ := cols_shape ds
    have eq := matrix_inj hv hw (width.trans width'.symm) (rs.symm.trans ts)
    exact ⟨num, (paired cs ds).2 ⟨rfl, eq⟩⟩
  · rintro ⟨num, cols⟩
    rw [← num] at ds ts
    obtain ⟨fields, rfl⟩ := (paired cs ds).1 cols
    cases x; cases y; cases fields; cases rs.trans ts.symm; rfl

theorem eq_iff_scan_eq {a b : Ordered.Observation} {bytes other : Silmaril.Formats.Bytes} {x y : V2.FlatTable}
    (ha : Ordered.relation bytes a) (hb : Ordered.relation other b)
    (left : Agrees a x) (right : Agrees b y) : x = y ↔ a = b := by
  obtain ⟨_, _, _, rfl⟩ := ha
  obtain ⟨_, _, _, rfl⟩ := hb
  rw [agrees_eq_iff left right, Ordered.ofColumns_inj]
  simp only [Ordered.rowCount_ofColumns, Ordered.toColumns_ofColumns]

theorem agrees_iff_read {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    (flat : V2.FlatTable) :
    Agrees (Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)) flat ↔
      Supported cols ∧ Category.readFile framing = .ok (table, cells.map Cells.kind, flat) := by
  constructor
  · intro agree
    have ok : Supported cols := by
      simpa only [Ordered.toColumns_ofColumns] using (agrees_shape agree).1
    obtain ⟨_, other, _, _, _, view, _, read⟩ := of_wire wire ok
    rw [(agrees_eq_iff view agree).2 ⟨rfl, rfl⟩] at read
    exact ⟨ok, read⟩
  · rintro ⟨ok, read⟩
    obtain ⟨_, other, _, _, _, view, _, same⟩ := of_wire wire ok
    cases Except.ok.inj (same.symm.trans read)
    exact view

theorem mixed_agreement {v1 v2 : KBytes} {framing : LegacyFraming v1} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    (ok : Supported cols) {limits : V2.Mixed.Limits} {batches : V2.AbstractTable}
    (member : V2.Mixed.Rel limits v2 batches) :
    let scan := Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)
    Lattice.v2Relation limits (kbytesOctets v2) batches.flatten ∧
      ∃ flat, Lattice.v1Relation (kbytesOctets v1) flat ∧
        Category.readFile framing = .ok (table, cells.map Cells.kind, flat) ∧
        (flat = batches.flatten ↔ Agrees scan batches.flatten) := by
  obtain ⟨_, flat, _, _, _, view, point, read⟩ := of_wire wire ok
  refine ⟨⟨v2, rfl, batches, member, rfl⟩, flat, ⟨v1, rfl, point⟩, read, ?_⟩
  exact ⟨fun eq => eq ▸ view, fun match' => (agrees_eq_iff view match').2 ⟨rfl, rfl⟩⟩

theorem uncompressed_agreement {v1 v2 : KBytes} {framing : LegacyFraming v1} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    {limits : V2.Mixed.Limits} {batches : V2.AbstractTable}
    (member : V2.Rel limits.observation v2 batches)
    (rows : batches.rowCount ≤ limits.observation.totalRows)
    (size : batches.fields.length * batches.rowCount ≤ limits.observation.totalCells)
    (agree : Agrees (Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)) batches.flatten) :
    Lattice.v1Relation (kbytesOctets v1) batches.flatten ∧
      Lattice.v2Relation limits (kbytesOctets v2) batches.flatten ∧
      Category.readFile framing = .ok (table, cells.map Cells.kind, batches.flatten) ∧
      Arrow.FileReader.readRows limits.observation v2 = .ok ⟨batches.fields, batches.batches⟩ := by
  have ok := ((agrees_iff_read wire _).1 agree).1
  obtain ⟨v2point, _, v1point, read, eq⟩ :=
    mixed_agreement wire ok (V2.Mixed.join_le (limits := limits) (.inl member))
  rw [eq.mpr agree] at v1point read
  refine ⟨v1point, v2point, read, V2.readRows_complete member ?_⟩
  simp [Arrow.Body.checkBudget, Nat.not_lt.mpr rows, Nat.not_lt.mpr size]

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Primitive
