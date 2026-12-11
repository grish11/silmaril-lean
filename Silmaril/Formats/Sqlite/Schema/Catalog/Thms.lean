module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Defs
import Silmaril.Proofs.Formats.Sqlite.Schema.Catalog.Read

/-! Exact recognition within the tree and record classes in `Defs`. -/

public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

open Integrity

variable {file : Bytes} {header : Header} {singlePage : Bool} {rows : Stored}

theorem readAt?_iff (singlePage : Bool) (file : Bytes) (header : Header) (rows : Stored) :
    readAt? singlePage file header = some rows ↔ RepresentsAt singlePage rows file header :=
  Proofs.Formats.Sqlite.Schema.Catalog.readAt?_iff ..

theorem read?_iff (singlePage : Bool) (file : Bytes) (rows : Stored) :
    read? singlePage file = some rows ↔ Represents singlePage rows file :=
  Proofs.Formats.Sqlite.Schema.Catalog.read?_iff ..

/-- Project the relation onto its readable files. Failure gives no corruption verdict. -/
theorem readable_iff (singlePage : Bool) (file : Bytes) :
    (read? singlePage file).isSome ↔ ∃ rows, Represents singlePage rows file := by
  simp [Option.isSome_iff_exists, read?_iff]

theorem Represents.unique {other : Stored} (h : Represents singlePage rows file)
    (k : Represents singlePage other file) : rows = other :=
  Option.some.inj (((read?_iff ..).mpr h).symm.trans ((read?_iff ..).mpr k))

theorem Represents.ordered (h : Represents singlePage rows file) :
    (rows.map fun row => row.1.toInt).Pairwise (· < ·) :=
  Proofs.Formats.Sqlite.Schema.Catalog.ordered h

theorem RepresentsAt.widen (h : RepresentsAt singlePage rows file header) :
    RepresentsAt false rows file header := by
  obtain ⟨enc, lo, hi, t, ht, _, cells⟩ := h
  exact ⟨enc, lo, hi, t, ht, by simp, cells⟩

/-- Exact restriction inside the wider domain, even for an empty catalog. -/
theorem RepresentsAt.single_iff (h : RepresentsAt false rows file header) :
    RepresentsAt true rows file header ↔ Tree.leftHeight? file header 1 1 = some 0 := by
  obtain ⟨a, b, c, t, ht, _, cells⟩ := h
  refine ⟨fun ⟨_, _, _, _, hu, one, _⟩ => (Proofs.Formats.Sqlite.Schema.Catalog.single_iff hu).mpr (one rfl),
    fun ok => ⟨a, b, c, t, ht, fun _ => (Proofs.Formats.Sqlite.Schema.Catalog.single_iff ht).mp ok, cells⟩⟩

theorem Represents.widen (h : Represents singlePage rows file) : Represents false rows file :=
  h.imp fun _ hr => hr.widen

/-- Every observed row, including its physical binding, survives widening. -/
theorem read?_widen (h : read? true file = some rows) : read? false file = some rows :=
  (read?_iff ..).mpr ((read?_iff ..).mp h).widen

/-- Equality of decoded page reads suffices within a common header scope.
For the single-leaf profile only page 1 needs to agree. -/
theorem RepresentsAt.transfer {other : Bytes} (h : RepresentsAt singlePage rows file header)
    (scope : Tree.Scope other header)
    (same : ∀ n, 1 ≤ n → n ≤ header.pageCount → (singlePage = true → n = 1) →
      Tree.readPage? file header n = Tree.readPage? other header n) :
    RepresentsAt singlePage rows other header :=
  Proofs.Formats.Sqlite.Schema.Catalog.transfer h scope same

theorem textRows?_iff (rows : Stored) (out : List SchemaRow) :
    rows.textRows? = some out ↔
      List.Forall₂ (fun r s => SchemaRow.ofRecord? r.2 = some s) rows out :=
  List.mapM_eq_some_iff_forall₂

end Silmaril.Formats.Sqlite.Schema.Catalog
