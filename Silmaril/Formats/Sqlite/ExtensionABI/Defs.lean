module

public import Silmaril.Formats.Sqlite.ABI.Layout.Defs
public import Silmaril.Formats.Sqlite.ExtensionABI.Declarations.Defs

/-! # Complete SQLite extension declarations

Only the extension header completes the API table. `Object Handle.apiRoutines`
continues to describe the incomplete declaration from sqlite3.h.
-/

@[expose] public section
namespace Silmaril.SqliteABI.ExtensionABI

def Signature.atom (s : Signature) : Atom := .callback s.cType

/-- A named callback can also be queried independently of its enclosing table. -/
def Slot.tree (s : Slot) (storage : Atom → Layout) : LayoutTree.Tree Atom :=
  .named s.name (s.signature.atom.tree storage)

instance : Declaration Slot := ⟨Slot.tree⟩
instance : LayoutLike Slot := Declaration.layoutLike _

/-- Identifies the complete declaration, including its release-specific tail. -/
inductive Table where
  | v35004 | v35103 | v35304 | v35401
  deriving DecidableEq, Repr

namespace Stable

/-- The function pointer typedef in all five pinned releases. -/
abbrev sqlite3_loadext_entry := Object (Slot.mk "sqlite3_loadext_entry" loadext)

end Stable

namespace V35004

export Stable (sqlite3_loadext_entry)

abbrev table := Table.v35004
abbrev sqlite3_api_routines := Object table

def build : Build :=
  ⟨"3.50.4", 3050004,
   "2025-07-30 19:33:53 4d8adfb30e03f9cf27f800a2c1ba3c48fb4ca1b08b0f5ed59a4d5ecbf45e20a3",
   ["SQLITE_THREADSAFE=1"]⟩

end V35004

namespace V35103

export Stable (sqlite3_loadext_entry)

def slots := Stable.slots ++ additions

abbrev table := Table.v35103
abbrev sqlite3_api_routines := Object table

def build : Build :=
  ⟨"3.51.3", 3051003,
   "2026-03-13 10:38:09 737ae4a34738ffa0c3ff7f9bb18df914dd1cad163f28fd6b6e114a344fe6d618",
   ["SQLITE_THREADSAFE=1"]⟩

end V35103

namespace V35304

export Stable (sqlite3_loadext_entry)

def slots := V35103.slots ++ additions

abbrev table := Table.v35304
abbrev sqlite3_api_routines := Object table

def build : Build :=
  ⟨"3.53.4", 3053004,
   "2026-07-24 19:02:57 bf7c7f30031888f4e796e429ab3978879485813aaca6f641c7b33e4e09459bcc",
   ["SQLITE_THREADSAFE=1"]⟩

end V35304

/-! The two pinned 3.53 releases have byte-identical extension headers. -/
namespace V35300

export Silmaril.SqliteABI.V35300 (build)
export V35304 (additions slots table sqlite3_api_routines)
export Stable (sqlite3_loadext_entry)

end V35300

namespace V35401

export Stable (sqlite3_loadext_entry)
export Silmaril.SqliteABI.V35401 (build)

abbrev table := Table.v35401
abbrev sqlite3_api_routines := Object table

end V35401

namespace Table

def slots : Table → List Slot
  | .v35004 => Stable.slots
  | .v35103 => V35103.slots
  | .v35304 => V35304.slots
  | .v35401 => V35304.slots ++ V35401.additions

/-- Source annotations erased by stock preprocessing. -/
def cdecl : Table → List String
  | .v35004 | .v35103 | .v35304 => []
  | .v35401 => V35401.cdecl

def slot (t : Table) (i : Fin t.slots.length) : Slot := t.slots.get i

def tree (t : Table) (storage : Atom → Layout) : LayoutTree.Tree Atom :=
  .named Handle.apiRoutines.cName
    (.record .struct false t.slots.length fun i => (t.slot i).tree storage)

instance : Declaration Table := ⟨tree⟩
instance : LayoutLike Table := Declaration.layoutLike _

variable {A : Type}

/-- Indexed rows of the same unpacked record as the inferred tree. -/
def layout (t : Table) (abi : A) [ABI.Aligned abi Atom] : CLayout.Layout t.slots.length :=
  CLayout.aggregate .struct false fun i => ABI.field abi (t.slot i).signature.atom

def index? (t : Table) (name : String) : Option (Fin t.slots.length) :=
  t.slots.findFinIdx? fun s => s.name == name

def offset? (t : Table) (abi : A) [ABI.Aligned abi Atom] (name : String) : Option Nat :=
  (t.index? name).map (t.layout abi).offset

end Table
end Silmaril.SqliteABI.ExtensionABI
