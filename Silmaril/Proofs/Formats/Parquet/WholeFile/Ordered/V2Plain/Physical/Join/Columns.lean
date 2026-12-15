module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Defs
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
open RecursiveSchema
open Tree.Occurrences (Tape)
open Tree.Physical.Rows (Payload tapes tape)

variable {limits : Int32ByteArrayGroup.Limits} {s : Scan.Schema String WholeFile.Kind}
  {sl : Snapshot.Limits} {snapshot : Snapshot.Checked} {compiled : Tree.Physical.Compiled sl snapshot}
  {caps : Tree.Physical.Limits} {group : Nat} {g : Footer.RowGroup} {cols : Scan.Columns s WholeFile.Value}

private theorem page_present {k : WholeFile.Kind} {f : Page.Frame} {xs : List (Option (WholeFile.Value k))}
    (h : PageSlots limits snapshot.bytes f k xs) (req : k.layout = .required) :
    xs.all Option.isSome = true := by
  cases k with
  | int32 layout =>
    obtain ⟨_, facts⟩ := h.1.facts
    exact (facts.required req).2.2
  | byteArray layout =>
    obtain ⟨_, facts⟩ := h.1.facts
    exact (facts.required req).2.2

private theorem fits_slot (i : Fin s.width) (slot : Option (WholeFile.Value (s.kind i).2))
    (present : (s.kind i).2.layout = .required → slot.isSome = true) :
    Fits (Physical.Batch.primitive s i) (Physical.atom (s.kind i).2.layout (Physical.payload (s.kind i).2) slot) := by
  unfold Physical.Batch.primitive
  generalize s.kind i = field at *
  obtain ⟨name, k⟩ := field
  cases k <;> rename_i layout <;> cases layout <;> cases slot
  all_goals first | exact .null rfl | apply Fits.present; rfl | cases present rfl

public theorem tape_column (input : Tree.Physical.GroupLeaves compiled caps group)
    (flat : compiled.schema.fields = Physical.Batch.fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val)
    (i : Fin s.width) :
    ∃ t, (tapes input)[i.val]? = some t ∧ Column cols.rowCount (Physical.Batch.primitive s i) t ∧
      t.atoms = (cols.values i).map (Physical.atom (s.kind i).2.layout (Physical.payload (s.kind i).2)) := by
  obtain ⟨width, matching, _⟩ := Physical.Batch.flat_layout flat
  have len : input.leaves.length = s.width := by simpa [width] using congrArg List.length input.ordered
  have h : i.val < input.leaves.length := len.symm ▸ i.isLt
  let l := input.leaves[i.val]
  have ordinal : l.column = i.val := by
    have index := congrArg (fun xs : List Nat => xs[i.val]?) input.ordered
    simpa [List.getElem?_map, List.getElem?_eq_getElem h, width, l] using index
  have selected : compiled.leaves[i.val]? = some l.bound.leaf := by simpa only [ordinal] using l.bound.selected
  obtain ⟨out, read, atoms⟩ := Physical.read_column i l.bound.carrier ordinal (matching i _ selected)
    groupAt wire (ordinal ▸ bounds i)
  cases Except.ok.inj (l.original.symm.trans read)
  let t := tape l.bound.carrier l.observation
  have eq : t.atoms = _ := (Tree.Physical.Rows.tape_atoms l.bound.carrier l.observation).trans atoms
  refine ⟨t, by simp [tapes, t, l, len], ⟨?_, ?_⟩, eq⟩
  · simpa [Tape.atoms, cols.length_eq] using congrArg List.length eq
  · intro a ha
    rw [eq] at ha
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp ha
    apply fits_slot
    intro req
    obtain ⟨_, _, fs, ps, _, _, _, _, _, pages, values⟩ := wire.2 i
    rw [values] at mem
    obtain ⟨xs, hx, owns⟩ := List.mem_flatten.mp mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact List.all_eq_true.mp (page_present (pages.get (pages.length_eq.symm ▸ hj) hj) req) x owns

private theorem total {α : Type} (f : α → Nat) (xs : List α) (n : Nat)
    (same : ∀ x ∈ xs, f x = n) (acc : Nat) :
    xs.foldl (fun a x => a + f x) acc = acc + xs.length * n := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    rw [List.foldl_cons, same.1, ih same.2, List.length_cons, Nat.succ_mul]
    omega

public theorem aligned_tapes (input : Tree.Physical.GroupLeaves compiled caps group)
    (flat : compiled.schema.fields = Physical.Batch.fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val) :
    List.Forall₂ (Column cols.rowCount) (List.ofFn (Physical.Batch.primitive s)) (tapes input).toList ∧
      Tree.Rows.slotCount (tapes input) = s.width * cols.rowCount ∧
      s.width * cols.rowCount = Tree.Rows.declaredSlots g := by
  have width := (Physical.Batch.flat_layout flat).1
  have groupEq := Option.some.inj (input.admission.original.symm.trans groupAt)
  have chunks : g.columns.length = s.width := groupEq ▸ input.admission.width.trans width
  have len : (tapes input).size = s.width := by
    simpa [tapes, width] using congrArg List.length input.ordered
  have col := tape_column input flat groupAt wire bounds
  refine ⟨?_, ?_, ?_⟩
  · apply List.forall₂_of_length_eq_of_get (by simp [len])
    intro i h k
    obtain ⟨t, atTape, ok, _⟩ := col ⟨i, by simpa using h⟩
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp atTape
    simpa using ok
  · unfold Tree.Rows.slotCount
    rw [← Array.foldl_toList]
    have all : ∀ t ∈ (tapes input).toList, t.slots.size = cols.rowCount := by
      intro t mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨_, atTape, ok, _⟩ := col ⟨j, by simpa [len] using hj⟩
      obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp atTape
      simpa using ok.1
    simpa [len] using total (fun t : Tape Payload => t.slots.size) _ _ all 0
  · have all : ∀ c ∈ g.columns, c.metadata.numValues.toNat = cols.rowCount := by
      intro c mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨_, _, _, _, atCol, count, _⟩ := wire.2 ⟨j, chunks ▸ hj⟩
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp atCol
      rw [count, wire.1]
    simpa [Tree.Rows.declaredSlots, chunks] using
      (total (fun c : Footer.ColumnChunk => c.metadata.numValues.toNat) _ _ all 0).symm

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
