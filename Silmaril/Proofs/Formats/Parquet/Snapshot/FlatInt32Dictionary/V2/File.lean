module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Group
import all Silmaril.Formats.Parquet.Snapshot.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.ToIpc.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.Thms
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatScan.RoundTrip.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary
open Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

namespace Fallback

public theorem indexed_groups {l : Limits} (f : File l) :
    List.Forall₂ (V2.Fallback.GroupWire l f.bytes f.footer.start f.fields) f.metadata.rowGroups f.parts :=
  f.ordered.imp fun _ _ w => of_indexed w

/-- Dictionary-only files keep the same bytes, descriptor, limits and table. -/
@[expose] public def embed {l : Limits} (f : File l) : V2.Fallback.File l :=
  ⟨f.bytes, f.footer, f.metadata, f.framed, f.wire, f.valid, f.root, f.fields, f.shape, f.parts,
    indexed_groups f⟩

public theorem budgets {l : Limits} (f : File l) (h : f.Fits) : (embed f).Fits :=
  ⟨h.bytes, h.columns, h.groups, h.rows, h.cells, h.group⟩

end Fallback

namespace Mixed

public theorem dictionary_groups {l : Limits} (f : V2.Fallback.File l) :
    List.Forall₂ (V2.Mixed.GroupWire l f.bytes f.footer.start f.fields) f.metadata.rowGroups f.parts :=
  f.ordered.imp fun _ _ w => of_dictionary w

/-- Files with a dictionary in every chunk keep the same bytes, descriptor, limits and table. -/
@[expose] public def embed {l : Limits} (f : V2.Fallback.File l) : V2.Mixed.File l :=
  ⟨f.bytes, f.footer, f.metadata, f.framed, f.wire, f.valid, f.root, f.fields, f.shape, f.parts,
    dictionary_groups f⟩

public theorem budgets {l : Limits} (f : V2.Fallback.File l) (h : f.Fits) : (embed f).Fits :=
  ⟨h.bytes, h.columns, h.groups, h.rows, h.cells, h.group⟩

variable {l : Limits} (f : V2.Mixed.File l)

private theorem shape : 0 < f.fields.length ∧ (f.fields.map (·.name)).Nodup := by
  obtain ⟨_, leaves, eq, _, _, _, _, pos, names, _⟩ := f.valid.schema
  have same := congrArg List.tail (eq.symm.trans f.shape)
  simp only [schemaElements, List.tail_cons] at same
  subst leaves
  simpa [List.map_map, Function.comp_def] using And.intro pos names

private theorem flat (fits : f.Fits) :
    FlatScan.flatSchema (ε := Unit) l.plain.groups f.metadata.schema = .ok f.fields := by
  rw [f.shape]
  exact FlatScan.flatSchema_of_fields f.root f.fields fits.columns (shape f).2

public theorem counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) := by
  have aux {gs : List Footer.RowGroup} {ps : List (Rows f.fields)}
      (all : List.Forall₂ (V2.Mixed.GroupWire l f.bytes f.footer.start f.fields) gs ps)
      (nonneg : ∀ g ∈ gs, 0 ≤ g.numRows) :
      ps.map List.length = gs.map (·.numRows.toNat) ∧
        (gs.map (·.numRows)).sum = (ps.flatten.length : Int) := by
    induction all with
    | nil => simp
    | @cons g rs gs ps w _ ih =>
      obtain ⟨sizes, sum⟩ := ih (fun t ht => nonneg t (.tail _ ht))
      have := nonneg g (by simp)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, sizes, sum,
        rowCount w (shape f).1, true_and]
      omega
  rw [f.valid.rows]
  exact aux f.ordered fun g mem => (f.valid.groups g mem).1

private theorem bound (fits : f.Fits) :
    bind l (ToIpc.schema f.fields) f.metadata = .ok (Internal.decodeGroup l (ToIpc.schema f.fields) f.fields) := by
  have names : List.ofFn (fun i => ((ToIpc.schema f.fields).kind i).1) = f.fields.map (·.name) := by
    change List.ofFn (FlatScan.Field.name ∘ fun i : Fin f.fields.length => f.fields[i.val]) = _
    rw [← List.map_ofFn, List.ofFn_getElem]
  have total : 0 ≤ f.metadata.numRows := by rw [(counts f).2]; omega
  simp [Snapshot.FlatInt32Dictionary.bind, Internal.bindCore, flat f fits, Except.mapError, Bind.bind, Except.bind,
    names, Int.not_lt.mpr total, Nat.not_lt.mpr fits.groups, Nat.not_lt.mpr fits.rows,
    Nat.not_lt.mpr fits.cells, Internal.decodeGroup]

public theorem source (fits : f.Fits) :
    let decode := Internal.decodeGroup l (ToIpc.schema f.fields) f.fields
    ∃ sn, Snapshot.check (Failure := Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      ToIpc.openSource l (f.fields.map ToIpc.ipcField) f.bytes = .ok ⟨sn, f.fields, decode⟩ ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts := by
  obtain ⟨sn, checked, bytes, footer, metadata⟩ :=
    Snapshot.check_flat_int32_wire (Failure := Error) f.framed f.wire f.valid
  refine ⟨sn, checked, bytes, footer, metadata, ?_, ?_⟩
  · simp [ToIpc.openSource, Nat.not_lt.mpr fits.bytes, checked, metadata, flat f fits, bound f fits,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨count, at_⟩ := Snapshot.check_groups checked
  rw [metadata] at count at_
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_of_length_eq_of_get (by simp [count, f.ordered.length_eq])
  intro i _ hi
  simp only [List.get_eq_getElem, List.getElem_range]
  have gi := f.ordered.length_eq.symm ▸ hi
  let g := f.metadata.rowGroups[i]
  have mem : g ∈ f.metadata.rowGroups := List.getElem_mem gi
  have found : sn.groupAt i = some g := (at_ i).trans (List.getElem?_eq_getElem gi)
  obtain ⟨nonneg, _, paths, _⟩ := f.valid.groups g mem
  have arity : f.fields.length = g.columns.length := by
    simpa [f.shape, schemaElements] using (congrArg List.length paths).symm
  obtain ⟨size, cells⟩ := fits.group g mem
  obtain ⟨rows, batch, scan, _, _, typed⟩ :=
    group (f.ordered.get gi hi) (shape f).1 arity nonneg size cells
  apply (sn.readGroup_ok_iff _ _ _).mpr
  refine ⟨g, found, ?_, rows⟩
  change Internal.scanGroup l f.bytes f.footer.start f.fields g = _ at scan
  simpa [Internal.decodeGroup, Internal.decodeGroupCore, bytes, footer, scan, Bind.bind, Except.bind] using typed

private theorem denote {fields : List FlatScan.Field} {read : Nat → Except (Snapshot.Error Error) (Rows fields)}
    {is : List Nat} {parts : List (Rows fields)} (reads : is.mapM read = .ok parts) :
    Reader.denoteGroups read is = (parts, .eos) := by
  have pairs := List.mapM_eq_ok_iff_forall₂.mp reads
  clear reads
  induction pairs with
  | nil => rfl
  | cons first _ ih => simp [Reader.denoteGroups, first, ih]

public theorem events (fits : f.Fits) :
    readAll l (ToIpc.schema f.fields) f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema f.fields) f.bytes).collect = .ok ⟨f.denote, .eos⟩ := by
  obtain ⟨sn, checked, _, _, metadata, _, groups⟩ := source f fits
  let decode := Internal.decodeGroup l (ToIpc.schema f.fields) f.fields
  have opened : Snapshot.openSource l.plain.snapshot (bind l (ToIpc.schema f.fields)) f.bytes =
      .ok (sn.source decode) := by simp [Snapshot.openSource, checked, metadata, bound f fits, decode]
  rw [readAll_of_openSource fits.bytes opened]
  refine ⟨?_, sn.collect_readAll_success decode _ groups⟩
  rw [Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, decode, denote groups]

public theorem convert (fits : f.Fits) (ipc : Arrow.ObservationLimits) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes =
      (Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
        (f.parts.map (ToIpc.batchInput f.fields))).mapError ToIpc.Error.writer := by
  obtain ⟨_, _, _, _, _, opened, groups⟩ := source f fits
  simp [ToIpc.convert, opened, ToIpc.Bound.readGroups, groups, Except.mapError, Bind.bind, Except.bind]

public theorem readback (fits : f.Fits) {ipc : Arrow.ObservationLimits} {output : KBytes}
    (written : Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
      (f.parts.map (ToIpc.batchInput f.fields)) = .ok output) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes = .ok output ∧
      ∃ stream, Arrow.readStream ipc.ipc output = .ok stream ∧
        stream.fields = f.fields.map ToIpc.ipcField ∧
        stream.batches.map (·.metadata.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        Arrow.readRows ipc output = .ok ⟨stream.fields, f.parts.map (ToIpc.ipcRows f.fields)⟩ := by
  obtain ⟨st, read, fields, dims, rows, _⟩ := Arrow.StreamWriter.emit_roundtrip written
  refine ⟨by rw [convert f fits, written]; rfl, st, read, fields, ?_, ?_⟩
  · rw [dims, ← (counts f).1, List.map_map]
    rfl
  · rw [fields, rows, List.map_map]
    simp only [Function.comp_def, ToIpc.batchInput_observe]

end Mixed

namespace Fallback

variable {l : Limits} (f : V2.Fallback.File l)

public theorem counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) :=
  Mixed.counts (Mixed.embed f)

public theorem source (fits : f.Fits) :
    let decode := Internal.decodeGroup l (ToIpc.schema f.fields) f.fields
    ∃ sn, Snapshot.check (Failure := Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      ToIpc.openSource l (f.fields.map ToIpc.ipcField) f.bytes = .ok ⟨sn, f.fields, decode⟩ ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts :=
  Mixed.source (Mixed.embed f) (Mixed.budgets f fits)

public theorem events (fits : f.Fits) :
    readAll l (ToIpc.schema f.fields) f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema f.fields) f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Mixed.events (Mixed.embed f) (Mixed.budgets f fits)

public theorem convert (fits : f.Fits) (ipc : Arrow.ObservationLimits) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes =
      (Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
        (f.parts.map (ToIpc.batchInput f.fields))).mapError ToIpc.Error.writer :=
  Mixed.convert (Mixed.embed f) (Mixed.budgets f fits) ipc

public theorem readback (fits : f.Fits) {ipc : Arrow.ObservationLimits} {output : KBytes}
    (written : Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
      (f.parts.map (ToIpc.batchInput f.fields)) = .ok output) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes = .ok output ∧
      ∃ stream, Arrow.readStream ipc.ipc output = .ok stream ∧
        stream.fields = f.fields.map ToIpc.ipcField ∧
        stream.batches.map (·.metadata.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        Arrow.readRows ipc output = .ok ⟨stream.fields, f.parts.map (ToIpc.ipcRows f.fields)⟩ :=
  Mixed.readback (Mixed.embed f) (Mixed.budgets f fits) written

end Fallback

variable {l : Limits} (f : File l)

public theorem counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) :=
  Fallback.counts (Fallback.embed f)

public theorem source (fits : f.Fits) :
    let decode := Internal.decodeGroup l (ToIpc.schema f.fields) f.fields
    ∃ sn, Snapshot.check (Failure := Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      ToIpc.openSource l (f.fields.map ToIpc.ipcField) f.bytes = .ok ⟨sn, f.fields, decode⟩ ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts :=
  Fallback.source (Fallback.embed f) (Fallback.budgets f fits)

public theorem events (fits : f.Fits) :
    readAll l (ToIpc.schema f.fields) f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema f.fields) f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Fallback.events (Fallback.embed f) (Fallback.budgets f fits)

public theorem convert (fits : f.Fits) (ipc : Arrow.ObservationLimits) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes =
      (Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
        (f.parts.map (ToIpc.batchInput f.fields))).mapError ToIpc.Error.writer :=
  Fallback.convert (Fallback.embed f) (Fallback.budgets f fits) ipc

public theorem readback (fits : f.Fits) {ipc : Arrow.ObservationLimits} {output : KBytes}
    (written : Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
      (f.parts.map (ToIpc.batchInput f.fields)) = .ok output) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes = .ok output ∧
      ∃ stream, Arrow.readStream ipc.ipc output = .ok stream ∧
        stream.fields = f.fields.map ToIpc.ipcField ∧
        stream.batches.map (·.metadata.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        Arrow.readRows ipc output = .ok ⟨stream.fields, f.parts.map (ToIpc.ipcRows f.fields)⟩ :=
  Fallback.readback (Fallback.embed f) (Fallback.budgets f fits) written

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2
