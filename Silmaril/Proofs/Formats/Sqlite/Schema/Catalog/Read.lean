module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Defs
import Silmaril.Formats.Sqlite.Integrity.Decoder.Thms
import Silmaril.Formats.Sqlite.Integrity.Integrated.Thms
import Silmaril.Formats.Sqlite.Integrity.Tree.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.Catalog

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity Silmaril.Formats.Sqlite.Schema.Catalog

variable {file : Bytes} {header : Header} {tree : Tree.BTree}

private theorem row_iff (count : Nat) (c : Cell) (r : Int64 × List Value) :
    row? count c = some r ↔ Stores count c r := by
  rcases r with ⟨id, fields⟩
  simp [row?, Stores, Option.map_eq_some_iff]
  grind

theorem single_iff (h : Tree.TableTree file header 1 tree) :
    Tree.leftHeight? file header 1 1 = some 0 ↔ ∃ leaf, tree = .leaf 1 leaf := by
  have hr := h.root
  cases h.realized with
  | leaf hp =>
    simp only [Tree.BTree.number] at hr
    subst_vars
    simp [Tree.leftHeight?, (Tree.readPage?_eq_some_iff ..).mpr hp]
  | node hp _ _ =>
    simp only [Tree.BTree.number] at hr
    subst_vars
    simp [Tree.leftHeight?, (Tree.readPage?_eq_some_iff ..).mpr hp]
    split <;> simp

theorem readAt?_iff (singlePage : Bool) (file : Bytes) (header : Header) (rows : Stored) :
    readAt? singlePage file header = some rows ↔ RepresentsAt singlePage rows file header := by
  simp only [readAt?, guard, RepresentsAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Tree.walk?_eq_some_iff, Integrated.rowsOf_eq, List.mapM_eq_some_iff_forall₂, row_iff]
  simp [pure, failure, and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨one, t, ht, cells⟩
    exact ⟨t, ht, fun on => (single_iff ht).mp (one on), cells⟩
  · rintro ⟨t, ht, one, cells⟩
    exact ⟨fun on => (single_iff ht).mpr (one on), t, ht, cells⟩

theorem read?_iff (singlePage : Bool) (file : Bytes) (rows : Stored) :
    read? singlePage file = some rows ↔ Represents singlePage rows file := by
  simp only [read?, Option.bind_eq_some_iff, readAt?_iff, Represents]
  constructor
  · rintro ⟨h, _, hr⟩
    exact ⟨h, hr⟩
  · rintro ⟨h, hr⟩
    obtain ⟨_, ht, _⟩ := hr.2.2.2
    exact ⟨h, decodeHeader?_of_headerAt ht.scope.headerAt, hr⟩

private theorem keys {count : Nat} {cells : List Cell} {rows : Stored}
    (h : List.Forall₂ (Stores count) cells rows) :
    cells.filterMap Cell.rowid = rows.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, ih]

theorem ordered {singlePage : Bool} {rows : Stored} (h : Represents singlePage rows file) :
    (rows.map fun row => row.1.toInt).Pairwise (· < ·) := by
  obtain ⟨_, _, _, _, _, ht, _, hs⟩ := h
  simpa [keys hs, Function.comp_def] using ht.rowids_lt

private theorem at_of_agree {other : Bytes} (h : tree.At file header)
    (same : ∀ entry ∈ tree.nodes,
      Tree.readPage? file header entry.1 = Tree.readPage? other header entry.1) :
    tree.At other header := by
  have move {n : Nat} {p : Tree.TablePage} (hp : Tree.PageAt file header n p)
      (he : Tree.readPage? file header n = Tree.readPage? other header n) :
      Tree.PageAt other header n p :=
    (Tree.readPage?_eq_some_iff ..).mp (he.symm.trans ((Tree.readPage?_eq_some_iff ..).mpr hp))
  induction h with
  | @leaf n l hp => exact .leaf (move hp (same (n, .leaf l) (by simp [Tree.BTree.nodes])))
  | @node n p cs hp hm _ ih =>
    refine .node (move hp (same (n, .interior p) (by simp [Tree.BTree.nodes]))) hm ?_
    intro child hc
    apply ih child hc
    intro entry he
    apply same entry
    rw [Tree.BTree.nodes, List.mem_cons, List.mem_flatten]
    exact Or.inr ⟨child.nodes, List.mem_map.mpr ⟨child, hc, rfl⟩, he⟩

theorem transfer {other : Bytes} {singlePage : Bool} {rows : Stored}
    (h : RepresentsAt singlePage rows file header)
    (scope : Tree.Scope other header)
    (same : ∀ n, 1 ≤ n → n ≤ header.pageCount → (singlePage = true → n = 1) →
      Tree.readPage? file header n = Tree.readPage? other header n) :
    RepresentsAt singlePage rows other header := by
  obtain ⟨enc, lo, hi, t, ht, one, cells⟩ := h
  refine ⟨enc, lo, hi, t, ⟨scope, ht.root, ?_, ht.uniform, ht.nodup, ht.range,
    ht.pages, ht.ordered⟩, one, cells⟩
  apply at_of_agree ht.realized
  intro entry he
  have hn : entry.1 ∈ t.pages := List.mem_map.mpr ⟨entry, he, rfl⟩
  obtain ⟨a, b⟩ := ht.range _ hn
  refine same _ a b fun on => ?_
  obtain ⟨leaf, rfl⟩ := one on
  simpa [Tree.BTree.pages, Tree.BTree.nodes] using hn

end Silmaril.Proofs.Formats.Sqlite.Schema.Catalog
