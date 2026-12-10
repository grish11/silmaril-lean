module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Resolved.Binding

public section

namespace Silmaril.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational.Resolved (Language Table Schema nameKey Ordered)

variable {L : Language} {E : Type}

theorem table_name (s : Schema L) (name : String) (t : Table L) (found : table? s name = some t) :
    nameKey t.name = nameKey name :=
  beq_iff_eq.mp (List.find?_some (p := fun x : Table L => nameKey x.name == nameKey name) found)

theorem table_wf (s : Schema L) (wf : s.WF) (name : String) (t : Table L)
    (found : table? s name = some t) : t.WF := by
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  exact wf.tables entry mem

theorem lookup_of_bind (s : Schema L) (source : TableSchema Affinity E)
    (c p : String) (child parent : Table L) (key : Key source.Index)
    (names : Option (Key String)) (pairs : List (Pair child parent))
    (hc : table? s c = some child) (hp : table? s p = some parent)
    (ok : bind? source child parent key names = some pairs) :
    lookup? s source c key p names = some ⟨child, parent, pairs⟩ := by
  simp [lookup?, hc, hp, ok]

theorem column_iff (t : Table L) (wf : t.WF) (name : String) (i : Fin t.width) :
    column? t name = some i ↔ nameKey (t.column i).name = nameKey name :=
  Proofs.SQLite.Relational.ForeignKey.Binding.column_iff t wf name i

/-- Explicit index scan after name resolution. Distinct *index* positions
are required: SQLite's inner loop does not mark requested names as used. -/
theorem eligible_iff_scan (t : Table L) (wf : t.WF) (key : Resolved.ColumnKey t.width)
    (wanted : List (Fin t.width)) (names : List String)
    (named : Named t wanted names) (distinct : key.positions.columns.Nodup) :
    eligible t key wanted = true ↔
      key.positions.columns.length = names.length ∧
      (∀ i ∈ key.positions.columns, nameKey (t.column i).name ∈ names.map nameKey) ∧
      (∀ k ∈ key.columns, nameKey k.collation = nameKey (t.collation k.value)) :=
  Proofs.SQLite.Relational.ForeignKey.Binding.eligible_iff_scan t wf key wanted names named distinct

theorem parent_iff (t : Table L) (wf : t.WF) (names : Option (Key String))
    (terms : List (Ordered (Fin t.width))) :
    parentTerms? t names = some terms ↔ ParentTarget t names terms :=
  Proofs.SQLite.Relational.ForeignKey.Binding.parent_iff t wf names terms

theorem bind_iff (source : TableSchema Affinity E) (child parent : Table L)
    (cw : child.WF) (pw : parent.WF) (key : Key source.Index) (names : Option (Key String))
    (pairs : List (Pair child parent)) :
    bind? source child parent key names = some pairs ↔
      ∃ ids terms, Named child ids (key.columns.map source.name) ∧
        ParentTarget parent names terms ∧ ids.length = terms.length ∧
        (terms.map (·.value)).Nodup ∧ ids.zip terms = pairs :=
  Proofs.SQLite.Relational.ForeignKey.Binding.bind_iff source child parent cw pw key names pairs

end Silmaril.SQLite.Relational.ForeignKey.Binding
