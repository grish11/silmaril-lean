module

public import Silmaril.Formats.Sqlite.File.Header.Fields.Category.Thms
public import Silmaril.Prelude.OffsetSet.Named.Category.Thms

/-! # Named fields of the SQLite database header

Each row pairs an existing wire field with its span. The carrier instances
reuse the plain offset interpretation, including its sorted representation.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

open OffsetSet

def Field.namedRows : List (Named.Row Field) := Field.all.map fun f => (f, f.span)

def namedFieldLayout : Named.Disjoint Field :=
  Named.Disjoint.ofCheck Field.namedRows (by decide +kernel)

@[simp] theorem mem_namedFieldLayout (f : Field) (s : Span) :
    (f, s) ∈ Named.rows namedFieldLayout ↔ f.span = s := by
  simp [namedFieldLayout, Named.listRows, Field.namedRows]

theorem erase_namedFieldLayout :
    Named.erase namedFieldLayout.val.members = offsets fieldLayout :=
  Named.erase_listRows Field.namedRows

@[simp] theorem offsets_namedFieldLayout : offsets namedFieldLayout = offsets fieldLayout :=
  (Named.erase_rows namedFieldLayout).symm.trans erase_namedFieldLayout

@[simp] theorem toDisjoint_namedFieldLayout : toDisjoint namedFieldLayout = fieldLayout :=
  SortedDisjoint.ext ((offsets_toDisjoint _).trans offsets_namedFieldLayout)

instance : Partition namedFieldLayout 0 100 :=
  Field.partition.congr offsets_namedFieldLayout.symm

instance : Fits namedFieldLayout 0 100 :=
  Field.rows_fit.congr offsets_namedFieldLayout.symm

instance : Named.HasDisjointRows Field Raw :=
  Named.HasDisjointRows.withOffsets (fun _ => namedFieldLayout) fun _ => erase_namedFieldLayout

@[simp] theorem toNamedDisjoint_fields (h : Raw) :
    Named.toNamedDisjoint h = namedFieldLayout := rfl

abbrev namedFieldObject : Named.DisjointObj Field := Named.DisjointObj.of Raw

@[simp] theorem forgetLabels_namedFieldObject :
    Named.DisjointObj.forgetLabels.obj namedFieldObject = fieldObject :=
  Named.DisjointObj.forgetLabels_of Raw

namespace Validated

instance : Named.HasDisjointRows Field Validated :=
  Named.HasDisjointRows.withOffsets (fun h => Named.toNamedDisjoint h.raw) fun _ =>
    erase_namedFieldLayout

@[simp] theorem toNamedDisjoint_fields (h : Validated) :
    Named.toNamedDisjoint h = namedFieldLayout := rfl

abbrev namedFieldObject : Named.DisjointObj Field := Named.DisjointObj.of Validated

@[simp] theorem forgetLabels_namedFieldObject :
    Named.DisjointObj.forgetLabels.obj namedFieldObject = fieldObject :=
  Named.DisjointObj.forgetLabels_of Validated

end Validated
end Silmaril.Formats.Sqlite.File.Header.Raw
