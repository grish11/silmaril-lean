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
    t.slots.length = if t = .v35304 then 277 else 279 :=
  Proofs.SqliteExtension.slotCount t

/-- Names and stock signatures are conserved, in order. -/
theorem commonSlots : Table.v35304.slots.IsPrefix Table.v35401.slots :=
  ⟨V35401.additions, rfl⟩

/-- Each common slot retains its index, byte span and alignment for the same leaf ABI. -/
theorem commonRows (abi : A) [ABI.Aligned abi Atom] :
    (Table.v35304.layout abi).rows.IsPrefix (Table.v35401.layout abi).rows :=
  Proofs.SqliteExtension.commonRows abi

/-- Exact byte size, alignment and ordered offsets on Linux x86-64 SysV. -/
theorem Table.sysvShape (t : Table) :
    (t.layout sysv).field.toPair = (t.slots.length * 8, 8) ∧
    ((t.layout sysv).rows.map fun r => r.span.start) =
      (List.range t.slots.length).map (· * 8) :=
  Proofs.SqliteExtension.sysvShape t

/-- The earlier stock releases reuse both the table and typedef instances. -/
theorem V35300.sameTrees (abi : A) [ABI.Aligned abi Atom] :
    treeOf V35300.sqlite3_api_routines = treeOf V35304.sqlite3_api_routines ∧
    treeIn abi V35300.sqlite3_api_routines = treeIn abi V35304.sqlite3_api_routines ∧
    treeOf V35300.sqlite3_loadext_entry = treeOf V35304.sqlite3_loadext_entry ∧
    treeIn abi V35300.sqlite3_loadext_entry = treeIn abi V35304.sqlite3_loadext_entry :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem V35304.tableTrees (abi : A) [ABI.Aligned abi Atom] :
    treeOf V35304.sqlite3_api_routines = treeOf (Object Table.v35304) ∧
    treeIn abi V35304.sqlite3_api_routines = treeIn abi (Object Table.v35304) :=
  ⟨rfl, rfl⟩

theorem V35401.tableTrees (abi : A) [ABI.Aligned abi Atom] :
    treeOf V35401.sqlite3_api_routines = treeOf (Object Table.v35401) ∧
    treeIn abi V35401.sqlite3_api_routines = treeIn abi (Object Table.v35401) :=
  ⟨rfl, rfl⟩

/-- Both names export the same function pointer typedef and use the same instances. -/
theorem entryTrees (abi : A) [ABI.Aligned abi Atom] :
    treeOf V35304.sqlite3_loadext_entry = treeOf V35401.sqlite3_loadext_entry ∧
    treeIn abi V35304.sqlite3_loadext_entry = treeIn abi V35401.sqlite3_loadext_entry :=
  ⟨rfl, rfl⟩

end Silmaril.SqliteABI.ExtensionABI
