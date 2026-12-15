# SQLite extension table layout

`sqlite3.h` declares the opaque tag `sqlite3_api_routines`.
`sqlite3ext.h` completes the struct and defines the function pointer typedef
`sqlite3_loadext_entry`. The [extension model](../../../Silmaril/Formats/Sqlite/ExtensionABI/Defs.lean)
uses separate type indices for the complete declarations. Importing it leaves
the [header model](sqlite-abi.md) opaque.

## Look up a slot

```lean
module
meta import Silmaril.Formats.Sqlite.ExtensionABI.Defs

open Silmaril Silmaril.SqliteABI.ExtensionABI

#eval (layoutOf V35401.sqlite3_api_routines).toPair                      -- (2232, 8)
#eval (treeIn ScalarABI.Target.i386SysV V35401.sqlite3_api_routines).layout.size -- 1116
#eval V35304.table.offset? SqliteABI.sysv "incomplete"                   -- none
#eval V35401.table.offset? SqliteABI.sysv "incomplete"                   -- some 2216
#eval Stable.loadext.cType  -- int (*)(sqlite3 *, char **, const sqlite3_api_routines *)
```

The [ordered catalogue](../../../Silmaril/Formats/Sqlite/ExtensionABI/Declarations/Defs.lean)
retains C member names, return types, ordered parameter types and variadic
status. Nested callbacks, qualifiers and typedefs appear in C type notation.
`table.index? name` returns a bounded index for `table.slot`.
For an individual slot `s`, query `treeOf (SqliteABI.Object s)`.
`treeOf Stable.sqlite3_loadext_entry` retains the typedef name and prototype.

Each tree uses `SqliteABI.Atom.callback` for function pointers.
`treeIn` and `layoutIn` accept any ABI with `ABI.Aligned abi SqliteABI.Atom`,
including a SQLite profile that assigns different storage to different
signatures. The default uses Linux x86-64 System V. No byte codec is needed.

## Release boundaries

| Extension namespace | Official archive | Stock slots | SysV byte size |
| --- | --- | ---: | ---: |
| `V35300` | [3.53.0](https://sqlite.org/2026/sqlite-amalgamation-3530000.zip) | 277 | 2216 |
| `V35304` | [3.53.4](https://sqlite.org/2026/sqlite-amalgamation-3530400.zip) | 277 | 2216 |
| `V35401` | [3.54.1](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip) | 279 | 2232 |

Each namespace exposes `build` with the version string, version number, source
ID and explicit defines. All three use `SQLITE_THREADSAFE=1` with other macros
at their stock values. The 3.53 extension headers are byte-identical and
share one table type. All three export one entry-point typedef.

The common prefix ends at `carray_bind_v2` (byte 2208). The 3.54.1 header
labels `incomplete` (2216) and `result_str` (2224) as additions in 3.54.0.
It also marks seven variadic pointers with `SQLITE_CDECL`. See
`V35401.cdecl` for their names. The stock macro expands to nothing.

[Theorems](../../../Silmaril/Formats/Sqlite/ExtensionABI/Thms.lean) identify
the trees of the version aliases and prove that the stock slot identities and
placement rows form prefixes for the same leaf ABI. `Table.sysvShape` proves
alignment 8 and offset `8 * i` for every zero-based slot index. These results
concern the declared objects. A slot can hold a null pointer. A running host
may supply a shorter table. The model makes no guarantee about other releases,
enabled features, calling conventions, pointee layout or safe invocation.

## Reproduce

Use the repository Lean toolchain, Python 3, curl and Clang on Linux x86-64.
Run from the repository root.

```sh
make check CHECK_TARGETS=+Silmaril.Formats.Sqlite.ExtensionABI.Axioms
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ExtensionABI.Axioms
scripts/check-sqlite-extension-abi.sh --pinned
```

The [generator](../../../scripts/sqlite-extension-declarations.py) checks
archive SHA-256 hashes and the published SHA3-256 of each amalgamation
([3.53.0](https://sqlite.org/releaselog/3_53_0.html),
[3.53.4](https://sqlite.org/releaselog/3_53_4.html),
[3.54.1](https://sqlite.org/releaselog/3_54_1.html)).
It prints the Lean declarations from Clang's C AST and reads the explicit
macro annotations from the source. Set `SQLITE_ARCHIVES` to a directory of
the three official zip files to run the probe offline with a cached image.

The [probe](../../../scripts/check-sqlite-extension-abi.sh) compares regenerated
declarations, then checks each official header pair using C assertions emitted
from the inferred trees. It checks the version, source ID, record and typedef
geometry, every offset and callback type, header-only opacity and absence of the
new slots in both older builds. A second pass defines `SQLITE_CDECL` as
`__attribute__((ms_abi))` to detect exactly which declarations change type.
This pass is a compiler test of annotation placement only.

`--pinned` compiles the assertions in Docker with the
[corpus GCC and Clang pair](../../../corpus/sqlite/equivalence/native-compilers/manifest.json).
Omit the flag to compile with host GCC and Clang. Both paths use host Clang
for regeneration. No SQLite code is linked or called.
