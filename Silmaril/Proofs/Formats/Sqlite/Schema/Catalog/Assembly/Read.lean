module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Assembly.Defs
public import Silmaril.Formats.Sqlite.BTree.Query.Ordered.Thms
import Silmaril.Formats.Sqlite.Schema.Catalog.Thms
import Silmaril.Formats.Sqlite.Integrity.Tree.Thms
import Silmaril.Formats.Sqlite.Integrity.Integrated.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.Catalog

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Schema.Catalog
open Silmaril.Formats.Sqlite.Integrity (Cell)

variable {count : Nat} {a : BTree.Wire.Tree.Assembly} {rows : Stored}

private theorem project {cs : List Cell} (h : cs.mapM (row? count) = some rows) :
    cs.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record))) = some rows.queryRows := by
  apply List.mapM_eq_some_iff_forall₂.mpr
  unfold Stored.queryRows
  rw [List.forall₂_map_right_iff]
  apply (List.mapM_eq_some_iff_forall₂.mp h).imp
  intro c r hr
  simp [row?, Option.map_eq_some_iff] at hr
  grind

theorem query (h : ofAssembly? count a = some rows) :
    a.root = 1 ∧ a.family = .table ∧
    BTree.Query.tableEntries? .utf8 a.entries = some rows.queryRows ∧
    rows.queryRows.Pairwise (fun x y => x.1 < y.1) := by
  simp [ofAssembly?, guard, pure, failure, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, root, _⟩, _, order, cs, cells, out⟩ := h
  obtain ⟨family, rs, decoded, keys⟩ := BTree.Query.tableEntries?_of_cells cells
  have eq : rs = rows.queryRows := Option.some.inj (keys.symm.trans (project out))
  subst rs
  exact ⟨root, family, decoded, BTree.Query.tableEntries?_ordered order decoded⟩

private theorem observe {cs ds : List Cell}
    (same : cs.map (fun c => (c.rowid, c.fields)) = ds.map (fun c => (c.rowid, c.fields))) :
    cs.mapM (row? count) = ds.mapM (row? count) := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all
  | cons c cs ih =>
    cases ds with
    | nil => simp at same
    | cons d ds =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      have one : row? count c = row? count d := by
        simp only [row?, Cell.Decoded, Cell.record, same.1.1, same.1.2]
        rfl
      simp only [List.mapM_cons, one, ih same.2]

variable {image : File.Image} {limits : BTree.Wire.Tree.Limits}

theorem overlap (t : Integrity.WholeImage.ReadTree image limits)
    {h : Integrity.Header} {tree : Integrity.Tree.BTree} {cs : List Cell}
    (enc : h.encoding = 1) (fmt : 1 ≤ h.schemaFormat ∧ h.schemaFormat ≤ 4)
    (countEq : image.pageCount = h.pageCount)
    (ht : Integrity.Tree.TableTree image.source h 1 tree)
    (root : t.assembly.root = 1) (number : t.assembly.tree.number = 1)
    (cells : Integrity.WholeImage.tableCells? t.assembly = some cs)
    (same : cs.map (fun c => (c.rowid, c.fields)) = tree.rows.map (fun c => (c.rowid, c.fields))) :
    ofAssembly? image.pageCount t.assembly = readAt? false image.source h := by
  have family := (BTree.Query.tableEntries?_of_cells cells).1
  have layout := t.layout
  simp only [Integrity.WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq, family] at layout
  obtain ⟨⟨⟨⟨claim, _⟩, _⟩, covered⟩, order⟩ := layout
  have nonempty := ht.scope.geometry.nonempty
  simp [ofAssembly?, readAt?, guard, countEq, nonempty, claim, root, number, covered, order,
    cells, enc, fmt, ht.walk?, Integrity.Integrated.rowsOf_eq, observe same]

end Silmaril.Proofs.Formats.Sqlite.Schema.Catalog
