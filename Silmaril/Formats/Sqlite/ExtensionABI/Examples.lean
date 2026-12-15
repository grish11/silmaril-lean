module

public import Silmaril.Formats.Sqlite.ExtensionABI.Thms
meta import Silmaril.Formats.Sqlite.ExtensionABI.Defs

namespace Silmaril.SqliteABI.ExtensionABI

example : partialLayoutOf (Object Handle.apiRoutines) = .error .opaque := by
  fail_if_success have := layoutOf (Object Handle.apiRoutines)
  fail_if_success have := layoutIn sysv (Object Handle.apiRoutines)
  rfl
example : LookupLayoutTree.tree? (Object Handle.apiRoutines) = none := rfl

example : (layoutOf V35401.sqlite3_loadext_entry).toPair = (8, 8) := rfl
example : (layoutIn ScalarABI.Target.i386SysV Stable.sqlite3_loadext_entry).size = 4 := rfl

-- The 3.50.4 table ends before the 64-bit database status callback.
#guard V35004.table.offset? sysv "setlk_timeout" == some 2160
#guard V35004.table.offset? sysv "db_status64" == none
#guard (layoutOf V35004.sqlite3_api_routines).toPair == (2168, 8)

-- The 3.51.3 table ends at db_status64.
#guard V35103.table.offset? sysv "db_status64" == some 2176
#guard V35103.table.offset? sysv "str_truncate" == none
#guard V35300.table.offset? sysv "str_truncate" == some 2184
#guard (layoutOf V35103.sqlite3_api_routines).toPair == (2184, 8)

-- The 3.53 and 3.54 headers agree through carray_bind_v2.
#guard Table.v35304.offset? sysv "carray_bind_v2" == some 2208
#guard Table.v35401.offset? sysv "carray_bind_v2" == some 2208
#guard Table.v35304.offset? sysv "incomplete" == none
#guard Table.v35304.offset? sysv "result_str" == none
#guard Table.v35401.offset? sysv "incomplete" == some 2216
#guard Table.v35401.offset? sysv "result_str" == some 2224
#guard (layoutOf V35401.sqlite3_api_routines).toPair == (2232, 8)
#guard (treeIn ScalarABI.Target.i386SysV V35401.sqlite3_api_routines).layout.toPair == (1116, 4)

end Silmaril.SqliteABI.ExtensionABI
