module

public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Defs
public import Silmaril.Formats.Feather.V1.Canonical.Defs
import Silmaril.Formats.Feather.V1.Canonical.Thms
import Silmaril.Formats.Feather.V1.Physical.Temporal.Thms
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Ordered

open Silmaril.Relational
open Silmaril.Formats.Feather Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Physical (Cells PhysicalColumn)
open Silmaril.Formats.Feather.Lattice.Lossless Silmaril.Formats.Feather.Lattice.Lossless.Ordered

private theorem payload_length {input : KBytes} {n start : Nat} {c : Column} {tagged : Cells}
    (w : Physical.ColumnWire input n start c tagged) : (payload tagged).length = n := by
  cases w with
  | fixed h | «variable» h | temporal _ _ h => simp [payload, feature, Value, h.cells]
  | category _ => simp [payload, feature, Value, Physical.indexCells]

private theorem aligned_layout {input : KBytes} {n start stop : Nat}
    {cols : List Column} {cells : List Cells} (w : Physical.ColumnsWire input n start cols cells stop) :
    Aligned n (Physical.physical cols cells) := by
  induction w with
  | nil => simp [Aligned, Physical.physical]
  | cons head tail ih =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact payload_length head
    · exact ih c rest

theorem wire_aligned {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols) :
    Aligned table.numRows cols := by
  rw [wire.observed]
  exact aligned_layout wire.layout

theorem rowCount_ofColumns {n : Nat} {cols : List PhysicalColumn} (h : Aligned n cols) :
    (ofColumns n cols h).rowCount = n :=
  AlignedColumns.length_toRows _

theorem column_ofColumns {n : Nat} {cols : List PhysicalColumn} (h : Aligned n cols)
    (i : Fin cols.length) :
    let obs := ofColumns n cols h
    obs.schema.kind i = (((cols.get i).name, (cols.get i).type), feature (cols.get i).cells) ∧
      obs.rows.map (fun row => row i) = payload (cols.get i).cells := by
  let columns : Scan.Columns (schema cols) Value :=
    ⟨n, fun j => payload (cols.get j).cells, fun j => h _ (List.get_mem cols j)⟩
  exact ⟨rfl, congrArg (fun x => x.values i) (AlignedColumns.ofRows_toRows columns)⟩

private theorem restore_payload (c : Cells) : restore (feature c) (payload c) = c := by
  cases c <;> rfl

theorem toColumns_ofColumns {n : Nat} {cols : List PhysicalColumn} (h : Aligned n cols) :
    toColumns (ofColumns n cols h) = cols := by
  unfold toColumns ofColumns Scan.Observation.ofColumns
  simp only [AlignedColumns.ofRows_toRows, schema, restore_payload]
  exact List.ofFn_getElem

theorem ofColumns_inj {n m : Nat} {xs ys : List PhysicalColumn}
    (hx : Aligned n xs) (hy : Aligned m ys) :
    ofColumns n xs hx = ofColumns m ys hy ↔ n = m ∧ xs = ys := by
  constructor
  · intro same
    have rows := congrArg Scan.Observation.rowCount same
    have cols := congrArg toColumns same
    simpa only [rowCount_ofColumns, toColumns_ofColumns] using And.intro rows cols
  · rintro ⟨rfl, rfl⟩
    rfl

theorem relation_lawful : FormatRelation.Lawful relation := by
  rintro bytes _ _ ⟨source, wire, _, rfl⟩ ⟨other, wire', _, rfl⟩
  cases physicalWireRelation_lawful wire wire'
  rfl

theorem of_wire {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols) :
    let obs := ofColumns table.numRows cols (wire_aligned wire)
    relation (kbytesOctets input) obs ∧
      obs.schema.width = table.columns.length ∧ obs.rowCount = table.numRows ∧
      Physical.readFile framing = .ok (toColumns obs) ∧
      (Canonical.readFile framing = .ok (toColumns obs) ↔
        ∀ b ∈ Canonical.fileBuffers input Int32.dataStart table.columns (cells.map Cells.kind),
          Canonical.ZeroPadded input b) := by
  let bs := (kbytesOctets input).toList
  have same : input ≈ KBytes.ofList bs := by
    change input.toList = (KBytes.ofList bs).toList
    rw [KBytes.toList_ofList]
    exact (Lattice.octets_toList input).symm
  have moved := wire.congr_of_equiv framing.inputWf (KBytes.wf_ofList bs) same
  refine ⟨⟨⟨table, cells, cols⟩, ⟨_, moved⟩, wire_aligned wire, rfl⟩, ?_⟩
  rw [toColumns_ofColumns]
  obtain ⟨read, _, width, _⟩ := Physical.readFile_ordered wire
  exact ⟨width, rowCount_ofColumns _, read, Canonical.readFile_of_physical_iff wire⟩

theorem relation_iff {input : KBytes} (wf : input.wf = true) (obs : Observation) :
    relation (kbytesOctets input) obs ↔
      ∃ (framing : LegacyFraming input) (table : V1.Table) (cells : List Cells)
        (cols : List PhysicalColumn) (wire : Physical.Wire framing table cells cols),
        obs = ofColumns table.numRows cols (wire_aligned wire) := by
  constructor
  · rintro ⟨source, ⟨framing, wire⟩, h, rfl⟩
    have same : KBytes.ofList (kbytesOctets input).toList ≈ input := by
      change (KBytes.ofList (kbytesOctets input).toList).toList = input.toList
      rw [KBytes.toList_ofList, Lattice.octets_toList]
    have moved := wire.congr_of_equiv framing.inputWf wf same
    exact ⟨_, _, _, _, moved, rfl⟩
  · rintro ⟨_, _, _, _, wire, rfl⟩
    exact (of_wire wire).1

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Ordered
