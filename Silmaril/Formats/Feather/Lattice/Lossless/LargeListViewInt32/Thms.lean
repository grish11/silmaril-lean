module

public import Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.Read

/-! Typed LargeListView agreement retains both names, the nested type,
height and nullable lists in order. For independently admitted files,
the visible charge follows from the logical slots. Physical child
storage, sharing and native batch boundaries can differ. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32

open Silmaril.Relational V2.LargeListViewInt32
open V2.ListViewInt32 (Layout FrameAt materialized)
open Arrow.ListInt32 hiding Field
open V2.LargeListViewInt32.File (parents children)

/-- The 64-bit and 32-bit view kinds remain distinct even with no records. -/
theorem schema_ne_view (out : File.Observed) (small : V2.ListViewInt32.File.Observed) :
    largeSchema (observe out).schema ≠ otherSchema (ListViewInt32.viewSchema (ListViewInt32.observe small).schema) := by
  intro eq
  have label := congrFun (eq_of_heq (PositionalSchema.mk.inj eq).2) (0 : Fin 1)
  cases congrArg Prod.snd label

/-- LargeListView and ordinary List are distinct even with no records. -/
theorem schema_ne_list (out : File.Observed) (plain : Stream.Observed) :
    largeSchema (observe out).schema ≠ otherSchema (ListViewInt32.listSchema (ListInt32.observe plain).schema) := by
  intro eq
  have label := congrFun (eq_of_heq (PositionalSchema.mk.inj eq).2) (0 : Fin 1)
  cases congrArg Prod.snd label

/-- Count all logical parents, including null and present empty lists. -/
theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.height out

/-- A null list, a present empty list and a present list with null children are distinct slots. -/
theorem slots (out : File.Observed) (i : Fin (observe out).schema.width) :
    (AlignedColumns.ofRows (observe out).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.slots out i

/-- Both names remain significant even with no records.
Comparison preserves the order and multiplicity of the lists and their nullable children. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.same_iff a b

/-- Each checked copy retains the LargeListView field and its nullable rows.
Zero projected columns still retain the original parent height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.projection out p

/-- At equal positive widths, projected observations agree exactly when the
original observations agree.
With zero projected columns only the heights must agree. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.project_iff a b p q

variable {limits other : Stream.Limits} {available more : Nat} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

/-- Recover all native batches and cuts, and each fresh indexed lookup. -/
theorem native (h : Admitted limits available input a) :
    File.read limits available input = .ok a ∧
      ∀ i, File.readAt limits available input i = .ok a.batches[i]? :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.native h

/-- The converse requires an independent index witness. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits available input a ↔ File.read limits available input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.admitted_iff w

/-- Compare file observations after both independent admissions. -/
theorem common_iff (left : Admitted limits available input a) (right : Admitted other more data b) :
    (File.read limits available input).map observe = (File.read other more data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.common_iff left right

/-- All physical children count. Visible selections count with multiplicity,
including visible null children. A null parent contributes zero visible slots. -/
theorem charges (h : Admitted limits available input a) :
    children a.batches = (a.batches.map fun x => x.decoded.children.length).sum ∧
    File.copies a.batches = materialized (flat a) :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.charges h

/-- Logical equality fixes the visible charge. The physical charge
depends on the original arrays and can vary. -/
theorem visible_eq (left : Admitted limits available input a) (right : Admitted other more data b)
    (eq : observe a = observe b) : File.copies a.batches = File.copies b.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.visible_eq left right eq

/-- The three independent cumulative caps hold for the admitted trace. -/
theorem bounds (h : Admitted limits available input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ children a.batches ≤ limits.totalChildren ∧
    materialized (flat a) ≤ available :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.bounds h

/-- Hold IPC limits fixed and tighten cumulative bounds. The result stays
the same whenever all three charges fit. The child count can depend on storage
even for the same logical observation. -/
theorem tighten_iff (h : Admitted limits available input a) {n c v : Nat}
    (rows : n ≤ limits.totalRows) (cells : c ≤ limits.totalChildren) (returned : v ≤ available) :
    Admitted { limits with totalRows := n, totalChildren := c } v input b ↔
      b = a ∧ (observe a).rowCount ≤ n ∧ children a.batches ≤ c ∧ materialized (flat a) ≤ v :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.tighten_iff h rows cells returned

/-- Equal scans with different physical counts can be separated by a
common cap. Use the exact logical height and visible charge of the second
file and the physical count of the first. IPC message limits stay fixed. -/
theorem separate (left : Admitted limits available input a)
    (right : Admitted limits available data b) (eq : observe a = observe b)
    (lt : children a.batches < children b.batches) :
    let tight := { limits with totalRows := (observe b).rowCount, totalChildren := children a.batches }
    Admitted tight (File.copies b.batches) input a ∧
      ∀ out, ¬ Admitted tight (File.copies b.batches) data out :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.separate left right eq lt

/-- Recover both signed LE64 words and the child array of the original block,
including every hidden or unused slot, independently of the Scan. -/
theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits available input a)
    {i size : Nat} {block : Arrow.FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.decoded.rows.length = l.parent.length ∧ x.decoded.views.length = l.parent.length ∧
      x.childCount = l.child.length ∧ x.decoded.children.length = l.child.length ∧
      4 * l.child.length ≤ (Arrow.Body.sliceBuffer body l.values).len ∧
      RowsAt l body x.decoded :=
  Proofs.Formats.Feather.Lattice.Lossless.LargeListViewInt32.physical w h pos fr sz

end Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32
