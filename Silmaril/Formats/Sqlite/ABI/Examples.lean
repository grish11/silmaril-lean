module

import Silmaril.Formats.Sqlite.ABI.Stock.Thms
import Silmaril.Formats.Sqlite.ABI.Target.Thms

/-! Queries for complete types, pointer-only handles and versioned callbacks. -/

namespace Silmaril.SqliteABI

example : ABI.layout sysv Handle.stmt.pointer = (8, 8) := rfl
example : ABI.layout sysv Alias.int64 = (8, 8) := rfl
example : (Aggregate.header .indexInfo).offset? sysv "estimatedRows" = some 72 := by decide +kernel
example : (Aggregate.internal .value).offset? sysv "flags" = some 20 := by decide +kernel
example : (Aggregate.internal .vdbeOp).offset? sysv "p4" = some 16 := by decide +kernel
example : (Aggregate.union .p4).offset? sysv "pExpr" = none := by decide +kernel
example : (Aggregate.union .memValue).offset? sysv "nZero" = some 0 := by decide +kernel

-- A typed carrier for struct sqlite3_index_constraint, as used by C record macros.
private structure IndexConstraint where
  iColumn : Int32
  op : UInt8
  usable : UInt8
  iTermOffset : Int32

private def IndexConstraint.record : CLayout.Record ScalarABI.CScalar 4 where
  members i := [CLayout.HasType.ty Int32, CLayout.HasType.ty UInt8,
    CLayout.HasType.ty UInt8, CLayout.HasType.ty Int32][i.val]

private def IndexConstraint.layout (abi : ScalarABI.Target := .x86_64SysV) :=
  IndexConstraint.record.layout abi

private instance : CLayout.HasType IndexConstraint := ⟨IndexConstraint.record.ty⟩

example : IndexConstraint.layout = (Aggregate.header .indexConstraint).layout sysv := rfl
example : (CLayout.storage IndexConstraint).toPair = (12, 4) := by decide +kernel

-- Compare the full union to a C record constructed independently by rank.
private def memValueC : CLayout.Record ScalarABI.CScalar 5 where
  kind := .union
  members i := .leaf ([.double, .longLong, .int, .pointer, .pointer] : List ScalarABI.CScalar)[i.val]

example : (Aggregate.union .memValue).layout sysv = memValueC.layout sysv.abi := rfl

-- Mem embeds the full union by value before its pointer and flag fields.
private def memC : CLayout.Record ScalarABI.CScalar 11 where
  members i :=
    ([memValueC.ty, .leaf .pointer, .leaf .int, .leaf .unsignedShort,
      .leaf .unsignedChar, .leaf .unsignedChar, .leaf .pointer, .leaf .int,
      .leaf .unsignedInt, .leaf .pointer, .leaf .pointer] : List (CLayout.Ty _))[i.val]

example : (Aggregate.internal .value).layout sysv = memC.layout sysv.abi := rfl
example : (memC.layout sysv.abi).member 0 = (memValueC.layout sysv.abi).field := rfl

-- Keep full callback signatures as distinct leaf IDs while preserving storage.
private def named : Profile (Profile ScalarABI.Target ScalarABI.CScalar) Atom := ⟨sysv, id⟩

example (r : Aggregate) : r.layout named = r.layout sysv :=
  Aggregate.layout_congr named sysv r (fun _ => rfl)

example : MethodTable.ioMethods.offset? sysv 1 "xShmMap" = none := by decide +kernel
example : MethodTable.ioMethods.offset? sysv 2 "xShmMap" = some 104 := by decide +kernel
example : MethodTable.ioMethods.offset? sysv 2 "xFetch" = none := by decide +kernel
example : MethodTable.ioMethods.offset? sysv 3 "xFetch" = some 136 := by decide +kernel
example : MethodTable.vfs.offset? sysv 1 "xCurrentTimeInt64" = none := by decide +kernel
example : MethodTable.vfs.offset? sysv 2 "xCurrentTimeInt64" = some 136 := by decide +kernel
example : MethodTable.vfs.offset? sysv 3 "zName" = none := by decide +kernel
example : MethodTable.vtabModule.offset? sysv 3 "xIntegrity" = none := by decide +kernel
example : MethodTable.vtabModule.offset? sysv 4 "xIntegrity" = some 192 := by decide +kernel

example (r : Aggregate) :
    r.layout (forTarget Target.clang64) = r.layout (forTarget Target.gcc64) :=
  r.clang64_layout.trans r.gcc64_layout.symm

-- Debian Clang 19 reports "pc" as its vendor under -dumpmachine.
private def debianClang : Target.X86Linux .clang := ⟨.x86_64, .pc, .gnu, rfl⟩

example : Target.target (forTarget debianClang) = debianClang := rfl
example (r : Aggregate) : r.layout (forTarget debianClang) = r.layout sysv :=
  r.target_layout _ rfl

end Silmaril.SqliteABI
