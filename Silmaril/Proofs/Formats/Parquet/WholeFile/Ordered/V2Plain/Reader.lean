module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Footer.Wire.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Int32ByteArrayGroup (Limits)

variable {limits : Limits} {source : Bytes}

theorem sequenceFin_complete {ε : Type} {n : Nat} {β : Fin n → Type}
    {f : (i : Fin n) → Except ε (β i)} {g : (i : Fin n) → β i}
    (each : ∀ i, f i = .ok (g i)) : sequenceFin f = .ok g := by
  induction n with
  | zero =>
    unfold sequenceFin
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    have rest := ih (fun i : Fin n => each i.succ)
    simp only [sequenceFin, each 0, rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    funext i
    cases i using Fin.cases <;> rfl

private theorem bind_leaf {s : Snapshot.Checked} {field : String × Kind} {i : Nat}
    {b : FlatColumn.Binding s (selection field)}
    (binds : FlatColumn.bindColumn s (selection field) = .ok b) (pos : b.columnOrdinal = i) :
    bindLeaf s i (leaf field) = .ok ⟨field, b⟩ := by
  have kind : leafKind (leaf field) = some field.2 := by
    obtain ⟨_, k⟩ := field
    cases k <;> rename_i l <;> cases l <;> rfl
  change FlatColumn.bindColumn s (selection ((leaf field).name, field.2)) = .ok b at binds
  simp only [bindLeaf, kind, binds, Except.mapError, bind, Except.bind, pos, ↓reduceIte, pure, Except.pure]
  rfl

private theorem open_checked (c : Ordered.Checked) (cap : source.length ≤ limits.maxFileBytes)
    (snapshot : Snapshot.check (Failure := Unit) limits.snapshot source = .ok c.snapshot)
    (binds : c.leaves.zipIdx.mapM (fun e => bindLeaf c.snapshot e.2 e.1) = .ok c.bound) :
    Ordered.openFile limits source = .ok c := by
  simp only [Ordered.openFile, Nat.not_lt.mpr cap, snapshot, ↓reduceIte, Except.mapError, bind, Except.bind]
  split
  · rename_i empty
    rw [c.shape] at empty
    contradiction
  · rename_i root leaves shape
    obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans c.shape)
    have ordered := And.intro c.boundLength c.positions
    simp only [dite_eq_left c.flat, binds, dite_eq_left ordered, pure, Except.pure]

private theorem schema_ext {a b : Scan.Schema String Kind} (width : a.width = b.width)
    (fields : ∀ i, a.kind i = b.kind (i.cast width)) : a = b := by
  obtain ⟨n, f⟩ := a
  obtain ⟨m, g⟩ := b
  change n = m at width
  subst m
  exact congrArg (PositionalSchema.mk n) (funext fields)

/-- Eliminate the schema equality before sequencing the dependent slot lists. -/
private theorem read_groups {c : Ordered.Checked} {schema : Scan.Schema String Kind}
    {groups : List (Scan.Columns schema Value)} (opened : Ordered.openFile limits source = .ok c)
    (same : c.schema = schema) (size : groups.length = c.snapshot.groupCount)
    (bindings : (i : Fin schema.width) → FlatColumn.Binding c.snapshot (selection (schema.kind i)))
    (at_ : ∀ i : Fin schema.width, c.bound[i.val]? = some ⟨schema.kind i, bindings i⟩)
    (each : ∀ j (h : j < groups.length), ∃ g, c.snapshot.groupAt j = some g ∧
      groups[j].rowCount = g.numRows.toNat ∧
      ∀ i, Bound.read limits j ⟨schema.kind i, bindings i⟩ = .ok (groups[j].values i)) :
    Ordered.readFile limits source = .ok ⟨schema, (groups.map AlignedColumns.toRows).flatten⟩ := by
  subst schema
  have bound (i : Fin c.schema.width) : c.binding i = bindings i := by
    have eq := at_ i
    rw [List.getElem?_eq_getElem i.isLt] at eq
    have pair : (⟨c.schema.kind i, c.binding i⟩ : Bound _) = ⟨c.schema.kind i, bindings i⟩ := Option.some.inj eq
    exact eq_of_heq (Bound.mk.inj pair).2
  have reads : (List.range c.snapshot.groupCount).mapM (c.readGroup limits) = .ok groups := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [size])
    intro j _ hj
    simp only [List.get_eq_getElem, List.getElem_range]
    obtain ⟨g, found, count, values⟩ := each j hj
    have seq : sequenceFin (β := fun i => List (Option (Value (c.schema.kind i).2)))
        (fun i => (c.bound.get i).read limits j) = .ok groups[j].values := by
      apply sequenceFin_complete
      intro i
      change Bound.read limits j ⟨c.schema.kind i, c.binding i⟩ = _
      rw [bound i]
      exact values i
    simp only [Ordered.Checked.readGroup, found, seq, bind, Except.bind, ← count,
      dite_eq_left groups[j].length_eq, pure, Except.pure]
  simp only [Ordered.readFile, opened, reads, bind, Except.bind, pure, Except.pure]

theorem open_bound {s : Snapshot.Checked} {schema : Scan.Schema String Kind}
    {root : Footer.SchemaElement} {leaves : List Footer.SchemaElement}
    (cap : source.length ≤ limits.maxFileBytes) (snapshot : Snapshot.check (Failure := Unit) limits.snapshot source = .ok s)
    (shape : s.metadata.schema = root :: leaves) (arity : root.numChildren = some (leaves.length : Int))
    (order : leaves = List.ofFn (fun i => leaf (schema.kind i)))
    (b : (i : Fin schema.width) → FlatColumn.Binding s (selection (schema.kind i)))
    (binds : ∀ i, FlatColumn.bindColumn s (selection (schema.kind i)) = .ok (b i))
    (pos : ∀ i, (b i).columnOrdinal = i.val) :
    ∃ c, Ordered.openFile limits source = .ok c ∧ c.schema = schema ∧
      ∃ eq : s = c.snapshot, c.bound = eq ▸ List.ofFn (fun i => (⟨schema.kind i, b i⟩ : Bound s)) := by
  let entry (i : Fin schema.width) : Bound s := ⟨schema.kind i, b i⟩
  let bound := List.ofFn entry
  have length : bound.length = leaves.length := by simp [bound, order]
  have positions : ∀ i (hi : i < bound.length), bound[i].binding.columnOrdinal = i := by
    intro i hi
    have idx : i < schema.width := by simpa [bound] using hi
    have eq : bound[i] = entry ⟨i, idx⟩ := by simp [bound]
    rw [eq]
    exact pos ⟨i, idx⟩
  let c : Ordered.Checked := ⟨s, root, leaves, shape, arity, bound, length, positions⟩
  have opened : Ordered.openFile limits source = .ok c := by
    apply open_checked c cap snapshot
    change leaves.zipIdx.mapM (fun e => bindLeaf s e.2 e.1) = .ok bound
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [length])
    intro i _ hi
    have idx : i < schema.width := by simpa [bound] using hi
    have h := bind_leaf (binds ⟨i, idx⟩) (pos ⟨i, idx⟩)
    simpa [order, bound, entry] using h
  have same : c.schema = schema := by
    apply schema_ext (by simp [Ordered.Checked.schema, c, bound])
    intro i
    simp [Ordered.Checked.schema, c, bound, entry]
    rfl
  exact ⟨c, opened, same, rfl, rfl⟩

theorem readFile_complete (file : File limits) (fits : file.ReaderFits) :
    Ordered.readFile limits file.bytes = .ok file.denote := by
  obtain ⟨s, snapshot, columns⟩ := file.read_columns
  have metadata := Snapshot.check_metadata snapshot (Footer.readFooter_flat_wire file.framed file.wire)
  obtain ⟨size, lookup⟩ := Snapshot.check_groups snapshot
  rw [metadata] at size lookup
  obtain ⟨root, leaves, shape, _, _, _, arity, _⟩ := file.validated.schema
  have order : leaves = List.ofFn (fun i => leaf (file.schema.kind i)) := by
    simpa only [shape, List.tail_cons] using file.leaves
  choose b binds pos reads using columns
  obtain ⟨c, opened, same, eq, bound⟩ :=
    open_bound fits.bytes snapshot (metadata ▸ shape) arity order b binds pos
  subst s
  apply read_groups opened same (file.ordered.length_eq.symm.trans size.symm) b
  · intro i
    simp [bound]
  intro j hj
  have hg : j < file.metadata.rowGroups.length := file.ordered.length_eq.symm ▸ hj
  obtain ⟨rows, cols⟩ := file.ordered.get hg hj
  refine ⟨_, (lookup j).trans (List.getElem?_eq_getElem hg), rows, ?_⟩
  intro i
  obtain ⟨chunk, _, _, _, pos, _⟩ := cols i
  obtain ⟨caps, crc⟩ := fits.chunks _ (List.getElem_mem hg) chunk (List.mem_of_getElem? pos)
  exact reads i j hj _ chunk (List.getElem?_eq_getElem hg) pos caps crc

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader
