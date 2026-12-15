module

public import Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.Agreement
import Silmaril.Formats.Feather.V2.LargeListViewInt32.File.Thms
import Silmaril.Formats.Feather.V2.LargeListViewInt32.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32

open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Feather.V2.ListViewInt32 (Layout FrameAt materialized)
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.LargeListViewInt32
open Silmaril.Formats.Feather.V2.LargeListViewInt32.File (parents children)
open Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32

variable {limits other : Stream.Limits} {available more : Nat} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

public theorem native (h : Admitted limits available input a) :
    File.read limits available input = .ok a ∧
      ∀ i, File.readAt limits available input i = .ok a.batches[i]? := by
  obtain ⟨_, ⟨w⟩, rest⟩ := h
  have r := (File.whole_iff w a).mpr rest
  exact ⟨r, fun _ => File.read_indexed w r⟩

public theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits available input a ↔ File.read limits available input = .ok a :=
  ⟨fun h => (native h).1, fun r => ⟨ix, ⟨w⟩, (File.whole_iff w a).mp r⟩⟩

public theorem common_iff (left : Admitted limits available input a) (right : Admitted other more data b) :
    (File.read limits available input).map observe = (File.read other more data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b := by
  rw [(native left).1, (native right).1]
  simpa [Except.map] using same_iff a b

private theorem flatten_cost (bs : List Batch) :
    materialized (bs.flatMap fun x => x.decoded.rows) =
      (bs.map fun x => materialized x.decoded.rows).sum := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [materialized, List.map_append, List.sum_append]

public theorem charges (h : Admitted limits available input a) :
    children a.batches = (a.batches.map fun x => x.decoded.children.length).sum ∧
    File.copies a.batches = materialized (flat a) := by
  obtain ⟨_, _, _, blocks, _⟩ := h
  obtain ⟨physical, returned⟩ := File.totals blocks
  exact ⟨physical, returned.trans (flatten_cost a.batches).symm⟩

public theorem visible_eq (left : Admitted limits available input a) (right : Admitted other more data b)
    (eq : observe a = observe b) : File.copies a.batches = File.copies b.batches := by
  rw [(charges left).2, (charges right).2, ((same_iff a b).mp eq).2.2]

public theorem bounds (h : Admitted limits available input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ children a.batches ≤ limits.totalChildren ∧
    materialized (flat a) ≤ available := by
  rw [height, ← (charges h).2]
  obtain ⟨_, _, _, _, cap⟩ := h
  exact ⟨cap.1.1, cap.1.2, cap.2⟩

public theorem tighten_iff (h : Admitted limits available input a) {n c v : Nat}
    (rows : n ≤ limits.totalRows) (cells : c ≤ limits.totalChildren) (returned : v ≤ available) :
    Admitted { limits with totalRows := n, totalChildren := c } v input b ↔
      b = a ∧ (observe a).rowCount ≤ n ∧ children a.batches ≤ c ∧ materialized (flat a) ≤ v := by
  constructor
  · intro smaller
    have fits := bounds smaller
    obtain ⟨ix, idx, field, blocks, cap⟩ := smaller
    have original : Admitted limits available input b :=
      ⟨ix, idx, field, blocks, ⟨cap.1.1.trans rows, cap.1.2.trans cells⟩, cap.2.trans returned⟩
    have same : b = a := Except.ok.inj ((native original).1.symm.trans (native h).1)
    subst b
    exact ⟨rfl, fits⟩
  · rintro ⟨rfl, heightCap, childCap, viewCap⟩
    rw [height] at heightCap
    rw [← (charges h).2] at viewCap
    obtain ⟨ix, idx, field, blocks, _⟩ := h
    exact ⟨ix, idx, field, blocks, ⟨heightCap, childCap⟩, viewCap⟩

public theorem separate (left : Admitted limits available input a)
    (right : Admitted limits available data b) (eq : observe a = observe b)
    (lt : children a.batches < children b.batches) :
    let tight := { limits with totalRows := (observe b).rowCount, totalChildren := children a.batches }
    Admitted tight (File.copies b.batches) input a ∧
      ∀ out, ¬ Admitted tight (File.copies b.batches) data out := by
  have rows := (bounds right).1
  have cells := (bounds left).2.1
  have allowance : File.copies b.batches ≤ available := by
    rw [(charges right).2]
    exact (bounds right).2.2
  refine ⟨(tighten_iff left rows cells allowance).mpr ?_, fun out h => ?_⟩
  · refine ⟨rfl, ?_, Nat.le_refl _, ?_⟩
    · rw [eq]
    · rw [← (charges left).2, visible_eq left right eq]
  · exact (Nat.not_le.mpr lt) ((tighten_iff right rows cells allowance).mp h).2.2.1

public theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits available input a)
    {i size : Nat} {block : FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.decoded.rows.length = l.parent.length ∧ x.decoded.views.length = l.parent.length ∧
      x.childCount = l.child.length ∧ x.decoded.children.length = l.child.length ∧
      4 * l.child.length ≤ (Silmaril.Formats.Arrow.Body.sliceBuffer body l.values).len ∧
      RowsAt l body x.decoded := by
  obtain ⟨field, rs, _⟩ := (File.whole_iff w a).mp (native h).1
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp pos
  have hj := hi.trans_eq rs.length_eq
  have visited := rs.get hi hj
  obtain ⟨count, cost, rows⟩ := File.BlockAt.payload visited fr sz
  obtain ⟨_, views, cells, bytes⟩ := spans rows
  exact ⟨a.batches[i], List.getElem?_eq_getElem hj, visited.1.trans field.symm,
    count, views, cost, cells, bytes, rows⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32
