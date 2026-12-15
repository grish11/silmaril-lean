module

public import Silmaril.Formats.Sqlite.ExtensionABI.Defs
import Silmaril.Proofs.Formats.Sqlite.ExtensionABI.Placement

/-! # SQLite extension geometry in the pinned extension headers -/

public section
namespace Silmaril.SqliteABI.ExtensionABI

variable {A : Type}

theorem Table.layout_eq (t : Table) (abi : A) [ABI.Aligned abi Atom] :
    layoutIn abi (Object t) = (t.layout abi).field := rfl

theorem Table.default_eq (t : Table) :
    treeOf (Object t) = treeIn sysv (Object t) := rfl

theorem Table.slotCount (t : Table) :
    t.slots.length = if t = .v35103 then 273 else if t = .v35304 then 277 else 279 :=
  Proofs.SqliteExtension.slotCount t

/-- The complete 3.51.3 declaration precedes the four 3.53 additions. -/
theorem V35103.slotsPrefix : Table.v35103.slots.IsPrefix Table.v35304.slots :=
  ⟨V35304.additions, rfl⟩

/-- The 3.53 names and stock signatures are conserved, in order. -/
theorem commonSlots : Table.v35304.slots.IsPrefix Table.v35401.slots :=
  ⟨V35401.additions, rfl⟩

/-- Each common slot retains its index, byte span and alignment for the same leaf ABI. -/
theorem Table.placementPrefix {t u : Table} (abi : A) [ABI.Aligned abi Atom]
    (h : t.slots.IsPrefix u.slots) : (t.layout abi).rows.IsPrefix (u.layout abi).rows :=
  Proofs.SqliteExtension.placementPrefix abi h

theorem V35103.rowsPrefix (abi : A) [ABI.Aligned abi Atom] :
    (Table.v35103.layout abi).rows.IsPrefix (Table.v35304.layout abi).rows :=
  Table.placementPrefix abi V35103.slotsPrefix

theorem commonRows (abi : A) [ABI.Aligned abi Atom] :
    (Table.v35304.layout abi).rows.IsPrefix (Table.v35401.layout abi).rows :=
  Table.placementPrefix abi commonSlots

/-- Exact byte size, alignment and ordered offsets on Linux x86-64 SysV. -/
theorem Table.sysvShape (t : Table) :
    (t.layout sysv).field.toPair = (t.slots.length * 8, 8) ∧
    ((t.layout sysv).rows.map fun r => r.span.start) =
      (List.range t.slots.length).map (· * 8) :=
  Proofs.SqliteExtension.sysvShape t

/-! Aliases share the full providers, including their geometry proofs. -/

theorem V35103.instances (abi : A) [ABI.Aligned abi Atom] :
    (inferInstance : HasLayoutTree V35103.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTree (Object Table.v35103) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35103.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object Table.v35103) Atom) ∧
    (inferInstance : HasLayoutTree V35103.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTree Stable.sqlite3_loadext_entry Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35103.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTreeIn abi Stable.sqlite3_loadext_entry Atom) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem V35304.instances (abi : A) [ABI.Aligned abi Atom] :
    (inferInstance : HasLayoutTree V35304.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTree (Object Table.v35304) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35304.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object Table.v35304) Atom) ∧
    (inferInstance : HasLayoutTree V35304.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTree Stable.sqlite3_loadext_entry Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35304.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTreeIn abi Stable.sqlite3_loadext_entry Atom) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem V35300.instances (abi : A) [ABI.Aligned abi Atom] :
    (inferInstance : HasLayoutTree V35300.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTree V35304.sqlite3_api_routines Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35300.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTreeIn abi V35304.sqlite3_api_routines Atom) ∧
    (inferInstance : HasLayoutTree V35300.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTree Stable.sqlite3_loadext_entry Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35300.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTreeIn abi Stable.sqlite3_loadext_entry Atom) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem V35401.instances (abi : A) [ABI.Aligned abi Atom] :
    (inferInstance : HasLayoutTree V35401.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTree (Object Table.v35401) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35401.sqlite3_api_routines Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object Table.v35401) Atom) ∧
    (inferInstance : HasLayoutTree V35401.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTree Stable.sqlite3_loadext_entry Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35401.sqlite3_loadext_entry Atom) =
      (inferInstance : HasLayoutTreeIn abi Stable.sqlite3_loadext_entry Atom) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.SqliteABI.ExtensionABI
