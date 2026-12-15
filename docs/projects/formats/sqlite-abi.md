# SQLite C object layouts

This catalogue describes [SQLite 3.54.1](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
in the [default library build](../../../corpus/sqlite/package.toml) on Linux x86-64
System V (LP64). It is independent of SQL storage classes and the on-disk format.

## Choose a declaration

Import `Silmaril.Formats.Sqlite.ABI.Defs` and open `Silmaril.SqliteABI`.
The [declarations](../../../Silmaril/Formats/Sqlite/ABI/Declarations/Defs.lean)
expand scalar typedefs to C ranks and retain pointer types and callback signatures.

| Code | What it describes |
| --- | --- |
| `Alias.int64` | `sqlite3_int64`, a signed `long long` in this build |
| `Handle.stmt.pointer` | `sqlite3_stmt *`. There is no size instance for `Handle` itself. |
| `Aggregate.header .indexInfo` | A complete public struct from `sqlite3.h` |
| `Aggregate.internal .value` | The private definition of `sqlite3_value`, also called `Mem` |
| `Aggregate.union .memValue` | The union stored by value in `Mem.u` |

`Silmaril.ABI.layout sysv code` returns size and alignment in bytes.
An aggregate's `layout sysv` includes indexed C members and offsets.
`(Aggregate.internal .vdbeOp).offset? sysv "p4"` returns `some 16`.
All arms of `p4union` start there. Unknown field names return `none`.
The [typed example](../../../Silmaril/Formats/Sqlite/ABI/Examples.lean)
builds `sqlite3_index_constraint` from `CLayout.HasType` fields and proves
its complete layout agrees with `Aggregate.header .indexConstraint`.

For versioned callbacks use `MethodTable.ioMethods.offset? sysv 2 "xFetch"`.
It returns `none` until version 3, then `some 136`. The same API covers
`.vfs` and `.vtabModule`. Raw aggregate offsets describe the full declaration
regardless of a live object's `iVersion`. Check pointer validity separately.

## Reuse and verification

For another leaf vocabulary use `Profile A ι` with `abi : A`,
`idOf : Atom → ι` and `Silmaril.ABI.Aligned abi ι`. The map can distinguish
object pointers from callbacks. `sysv` gives both pointer storage.
`r.record idOf` is an unpacked `CLayout.Record` with nested unions and
arrays. [Theorems](../../../Silmaril/Formats/Sqlite/ABI/Thms.lean) identify the
C type's storage, recover each member, and transport the entire layout when
leaf storage agrees. [Aggregate.sysv_layout](../../../Silmaril/Formats/Sqlite/ABI/Stock/Thms.lean)
proves the size, alignment and ordered offsets for all 35 aggregates.

The optional [target adapter](../../../Silmaril/Formats/Sqlite/ABI/Target/Thms.lean)
forwards `HasTarget` from the underlying ABI. Use `forTarget t` to retain the
compiler family and triple. `Aggregate.target_layout` proves equality with
the compiler-neutral `sysv` when `t.scalar = .x86_64SysV`. This covers both
pinned compilers, including Clang’s `x86_64-pc-linux-gnu` spelling.

Run from the repository root with the pinned Lean toolchain.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.ABI.Axioms
scripts/check-sqlite-abi.sh --demo
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ABI.Examples
scripts/check-sqlite-abi.sh --pinned
```

The [probe](../../../scripts/check-sqlite-abi.sh) checks both source hashes,
then emits C assertions from Lean. Separate translation units include the
[header](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h)
and [amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c).
It checks sizes, alignments, offsets, type compatibility and incomplete tags.
It also requires a size mismatch when `SQLITE_ENABLE_EXPLAIN_COMMENTS` adds
`VdbeOp.zComment`.

`--pinned` uses Docker and the [corpus compiler pair](../../../corpus/sqlite/equivalence/native-compilers/manifest.json)
(GCC 14.2, Clang 19.1). Omit it to use host GCC and Clang. Both modes use
`-O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC`
and stop at `-fsyntax-only`. Agreement with these C sources is compiler
evidence. The Lean proofs concern the declared types and C layout model.

## Limits

The header exposes 23 complete records, including FTS5, R-tree and snapshot
declarations. Their presence does not imply enabled extensions. The 9 private
structs and 3 unions are specific to this release and configuration. The
flexible tails of `sqlite3_context` and `HiddenIndexInfo` contribute alignment
and zero elements to the base layout. Allocation lengths, active union arms,
bitfields, calling conventions and other build variants are outside this model.

The probe also checks two changes to the default flags, one at a time.
`SQLITE_DEBUG` grows [`Mem`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L24788)
from 56 to 72 bytes. `SQLITE_ENABLE_CURSOR_HINTS` adds the `Expr *pExpr` arm
to [`VdbeOp.p4`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L17727)
while the union stays 8 bytes. Matching sizes alone cannot establish that the
member list matches the stock build. Neither option is enabled in the pinned
compiler pair or covered by the stock layout theorem.
