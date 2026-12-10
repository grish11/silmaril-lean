module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Defs

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved (Language Table Schema nameKey Ordered)
open Silmaril.SQLite.Relational.ForeignKey.Binding

variable {L : Language} {E : Type}

theorem column_iff (t : Table L) (wf : t.WF) (name : String) (i : Fin t.width) :
    column? t name = some i ↔ nameKey (t.column i).name = nameKey name := by
  have sound (j) (found : column? t name = some j) :
      nameKey (t.column j).name = nameKey name :=
    beq_iff_eq.mp (List.find?_some (p := fun k => nameKey (t.column k).name == nameKey name) found)
  refine ⟨sound i, fun named => ?_⟩
  cases h : column? t name with
  | none => exact False.elim ((List.find?_eq_none.mp h) i (by simp) (beq_iff_eq.mpr named))
  | some j => exact congrArg some (wf.names ((sound j h).trans named.symm))

private theorem columns_iff (t : Table L) (wf : t.WF) (names : List String)
    (ids : List (Fin t.width)) :
    names.mapM (column? t) = some ids ↔ Named t ids names := by
  unfold Named
  induction names generalizing ids with
  | nil => cases ids <;> simp
  | cons n ns ih =>
    cases ids <;> simp [List.mapM_cons, Option.bind_eq_some_iff, column_iff t wf, ih]

theorem parent_iff (t : Table L) (wf : t.WF) (names : Option (Key String))
    (terms : List (Ordered (Fin t.width))) :
    parentTerms? t names = some terms ↔ ParentTarget t names terms := by
  cases names <;>
    simp [parentTerms?, ParentTarget, eligible, guard, columns_iff t wf, Option.bind_eq_some_iff]

theorem bind_iff (source : TableSchema Affinity E) (child parent : Table L)
    (cw : child.WF) (pw : parent.WF) (key : Key source.Index) (names : Option (Key String))
    (pairs : List (Pair child parent)) :
    bind? source child parent key names = some pairs ↔
      ∃ ids terms, Named child ids (key.columns.map source.name) ∧
        ParentTarget parent names terms ∧ ids.length = terms.length ∧
        (terms.map (·.value)).Nodup ∧ ids.zip terms = pairs := by
  simp [bind?, -List.mapM_map, Option.bind_eq_some_iff, columns_iff child cw, parent_iff parent pw, guard, and_assoc]

end Silmaril.Proofs.SQLite.Relational.ForeignKey.Binding
