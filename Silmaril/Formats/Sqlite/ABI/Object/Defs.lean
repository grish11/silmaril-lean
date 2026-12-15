module

public import Silmaril.Formats.Sqlite.ABI.Defs

/-! # Type indices for SQLite C declarations -/

@[expose] public section
namespace Silmaril.SqliteABI

/-- A type for requesting geometry. No Lean value, pointer or byte image is needed. -/
inductive Object {Code : Type} (code : Code) : Type

/-- Stock amalgamations with no optional feature macros besides the listed defines. -/
structure Build where
  version : String
  versionNumber : Nat
  sourceId : String
  defines : List String

/-! Public declarations shared by the five checked releases. -/
namespace Stable
export Silmaril.SqliteABI (PublicStruct Alias Handle MethodTable)

namespace PublicStruct
export Silmaril.SqliteABI.PublicStruct
  (file ioMethods vfs memMethods vtab indexInfo vtabCursor vtabModule indexConstraint indexOrderby
   indexConstraintUsage mutexMethods pcachePage pcacheMethods2 pcacheMethods snapshot
   rtreeGeometry rtreeQueryInfo fts5ExtensionApi fts5PhraseIter fts5TokenizerV2 fts5Tokenizer fts5Api
   cName fields)
end PublicStruct

namespace Alias
export Silmaril.SqliteABI.Alias
  (int64 uint64 legacyInt64 legacyUint64 rtreeDbl filename callback syscallPtr destructorType
   fts5ExtensionFunction cName atom)
end Alias

namespace Handle
export Silmaril.SqliteABI.Handle
  (db mutex apiRoutines stmt value context blob str pcache backup fts5Context fts5Tokenizer
   cName pointer)
end Handle

namespace MethodTable
export Silmaril.SqliteABI.MethodTable (ioMethods vfs vtabModule aggregate since? offset?)
end MethodTable

abbrev Struct (s : PublicStruct) := Object s
abbrev Typedef (a : Alias) := Object a
abbrev Opaque (h : Handle) := Object h
abbrev Pointer (h : Handle) := Object h.pointer

end Stable

/-! Original internal codes describe the stock 3.54.1 amalgamation. -/
namespace V35401
export Silmaril.SqliteABI (InternalStruct InternalUnion Aggregate Member)

namespace InternalStruct
export Silmaril.SqliteABI.InternalStruct
  (value context str backup funcDef vdbeOp walIndexHdr cellInfo hiddenIndexInfo cName fields)
end InternalStruct

namespace InternalUnion
export Silmaril.SqliteABI.InternalUnion (memValue p4 funcLinks cName fields record)
end InternalUnion

namespace Aggregate
export Silmaril.SqliteABI.Aggregate (header internal union cName count member kind record layout index? offset?)
end Aggregate

namespace Member
export Silmaril.SqliteABI.Member (atom array flex embedded ty)
end Member

def build : Build :=
  ⟨"3.54.1", 3054001,
   "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76",
   ["SQLITE_THREADSAFE=1"]⟩

abbrev Struct (s : InternalStruct) := Object s
abbrev Union (u : InternalUnion) := Object u

abbrev Backup := Struct .backup
abbrev P4 := Union .p4
abbrev VdbeOp := Struct .vdbeOp

end V35401

namespace V35300

def build : Build :=
  ⟨"3.53.0", 3053000,
   "2026-04-09 11:41:38 4525003a53a7fc63ca75c59b22c79608659ca12f0131f52c18637f829977f20b",
   ["SQLITE_THREADSAFE=1"]⟩

/-- Changed declarations, including the containing instruction because p4 is by value. -/
inductive Variant where
  | backup | p4 | vdbeOp
  deriving DecidableEq, Repr

abbrev Changed (v : Variant) := Object v

abbrev Backup := Changed .backup
abbrev P4 := Changed .p4
abbrev VdbeOp := Changed .vdbeOp

def Variant.current : Variant → Aggregate
  | .backup => .internal .backup
  | .p4 => .union .p4
  | .vdbeOp => .internal .vdbeOp

/-- The C spelling is shared even when the declaration changes. -/
def Variant.cName (v : Variant) : String := v.current.cName

/-- The two extra pointer arms occur between z and pFunc. -/
def p4Fields : List (String × Atom) :=
  let fs := InternalUnion.p4.fields
  fs.take 3 ++ [("pI64", .ptr "i64 *"), ("pReal", .ptr "double *")] ++ fs.drop 3

def backupFields : List (String × Member) :=
  InternalStruct.backup.fields.filter (fun f => f.1 != "zDestDb")

/-! Re-export individual codes. Exporting the whole newer enum here would
also expose the wrong declarations for backup, vdbeOp and p4. -/
namespace InternalStruct
export Silmaril.SqliteABI.InternalStruct
  (value context str funcDef walIndexHdr cellInfo hiddenIndexInfo)
export V35300.Variant (backup vdbeOp)
end InternalStruct

namespace InternalUnion
export Silmaril.SqliteABI.InternalUnion (memValue funcLinks)
export V35300.Variant (p4)
end InternalUnion

end V35300

/-! 3.53.4 has the newer backup and the same instruction as 3.53.0. -/
namespace V35304

def build : Build :=
  ⟨"3.53.4", 3053004,
   "2026-07-24 19:02:57 bf7c7f30031888f4e796e429ab3978879485813aaca6f641c7b33e4e09459bcc",
   ["SQLITE_THREADSAFE=1"]⟩

export V35401 (Backup)
export V35300 (P4 VdbeOp p4Fields)

namespace InternalStruct
export Silmaril.SqliteABI.InternalStruct
  (value context str backup funcDef walIndexHdr cellInfo hiddenIndexInfo)
export V35300.Variant (vdbeOp)
end InternalStruct

namespace InternalUnion
export Silmaril.SqliteABI.InternalUnion (memValue funcLinks)
export V35300.Variant (p4)
end InternalUnion

end V35304

namespace V35103

def build : Build :=
  ⟨"3.51.3", 3051003,
   "2026-03-13 10:38:09 737ae4a34738ffa0c3ff7f9bb18df914dd1cad163f28fd6b6e114a344fe6d618",
   ["SQLITE_THREADSAFE=1"]⟩

export V35300 (Backup backupFields)

/-- The smaller set of alternatives also changes the containing instruction. -/
inductive Variant where
  | p4 | vdbeOp
  deriving DecidableEq, Repr

abbrev Changed (v : Variant) := Object v
abbrev P4 := Changed .p4
abbrev VdbeOp := Changed .vdbeOp

def Variant.cName : Variant → String
  | .p4 => InternalUnion.p4.cName
  | .vdbeOp => InternalStruct.vdbeOp.cName

def p4Fields : List (String × Atom) :=
  V35300.p4Fields.filter (fun f => f.1 != "pIdx")

namespace InternalStruct
export Silmaril.SqliteABI.InternalStruct
  (value context str funcDef walIndexHdr cellInfo hiddenIndexInfo)
export V35300.Variant (backup)
export V35103.Variant (vdbeOp)
end InternalStruct

namespace InternalUnion
export Silmaril.SqliteABI.InternalUnion (memValue funcLinks)
export V35103.Variant (p4)
end InternalUnion

end V35103

/-! These stock internals share their declarations with 3.51.3. -/
namespace V35004

def build : Build :=
  ⟨"3.50.4", 3050004,
   "2025-07-30 19:33:53 4d8adfb30e03f9cf27f800a2c1ba3c48fb4ca1b08b0f5ed59a4d5ecbf45e20a3",
   ["SQLITE_THREADSAFE=1"]⟩

export V35103 (P4 VdbeOp p4Fields)
export V35300 (Backup backupFields)

namespace InternalStruct
export V35103.InternalStruct
  (value context str backup funcDef vdbeOp walIndexHdr cellInfo hiddenIndexInfo)
end InternalStruct

namespace InternalUnion
export V35103.InternalUnion (memValue p4 funcLinks)
end InternalUnion

end V35004
end Silmaril.SqliteABI
