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

## Ask for geometry by type

Import [ABI.Layout.Defs](../../../Silmaril/Formats/Sqlite/ABI/Layout/Defs.lean)
or [ABI.Layout.Thms](../../../Silmaril/Formats/Sqlite/ABI/Layout/Thms.lean)
and open `Silmaril SqliteABI`. `Object code` is an empty Lean type indexing
a declaration. No object, codec, pointer dereference or live database is needed.

```lean
module
import Silmaril.Formats.Sqlite.ABI.Layout.Thms
meta import Silmaril.Formats.Sqlite.ABI.Layout.Defs
meta import Silmaril.Prelude.LayoutTree.Traversal.Defs
open Silmaril SqliteABI

#eval (layoutOf (Stable.Struct .indexInfo)).toPair         -- (96, 8)
#eval (layoutIn ScalarABI.Target.i386SysV (Stable.Pointer .stmt)).size -- 4
#check treeOf (Stable.Typedef .callback)                   -- LayoutTree.Tree Atom
#check treeIn (forTarget Target.gcc64) (V35401.Struct .value)
#eval ((treeOf V35401.VdbeOp).leafAt? [6, 3]).map (·.offset) -- some 16
#eval partialLayoutOf (Stable.Opaque .value)               -- .error .opaque
#eval (layoutOf (Object (Member.flex Handle.value.pointer))).toPair -- (0, 8)
```

Use `LayoutLike.layout code` for the default geometry of a complete code.
`Object` accepts any `Atom`, `Alias`, `Member`, `Aggregate`, `PublicStruct`,
`InternalStruct`, `InternalUnion`, `MethodTable` or `V35300.Variant`.
`Object h` for a header `Handle` supports only partial queries.
`LookupLayoutTree.tree? (Stable.Opaque h)` returns `none`.

A record tree has a C name around an unpacked struct or union, with a named
child at each declaration index. A typedef keeps its own name around the
underlying atom. Leaves retain their rank, pointer spelling or callback
signature even when the profile maps them to identical storage. Flexible
tails use count zero. The original `Member` code distinguishes a flexible
tail from a fixed zero-length array.

`Object.default_tree` and `Object.default_layout` identify the default
instances with `sysv`. Pass a SQLite profile, a scalar table, a compiler
scalar profile or any ABI aligned on `Atom` to `treeIn` and `layoutIn`.
The [examples](../../../Silmaril/Formats/Sqlite/ABI/Layout/Examples.lean)
override callback storage and widen a pointer inside a nested union.
`Aggregate.placement_eq` equates the placement of inferred children with
the entire C layout. `Aggregate.treeIn_id` recovers the original C declaration
with its SQLite leaf identities. `Aggregate.leafAt?_bound` proves that any
successful indexed lookup preserves the path and fits inside the C object.
`Aggregate.embedded_bound` and
`InternalUnion.arm_offset` show that all arms fit at their common offset.

## Release boundaries

The [type indices and build metadata](../../../Silmaril/Formats/Sqlite/ABI/Object/Defs.lean)
record version strings, version numbers, source IDs and defines. `Stable`
re-exports the catalogued `sqlite3.h` object declarations shared by these
two stock releases. This covers neither the entire public API nor the
complete, release-specific `sqlite3ext.h` function table. It makes no
promise about earlier headers, later versions or other build flags.
`V35401` re-exports the original internal declarations. The unqualified
internal codes continue to mean 3.54.1. `V35300` supplies the differing
3.53.0 types. Both releases expose the original constructor names under
`InternalStruct` and `InternalUnion`. For example,
`Object V35300.InternalStruct.value` is the same type as
`Object V35401.InternalStruct.value`. The earlier namespace exports
individual constructors so that `V35300.InternalStruct.backup` resolves
to the 3.53.0 variant. `V35401.struct_instances`,
`V35401.union_instances` and `V35300.changed_instances` prove equality
of the inferred default and explicit-ABI tree providers with the
corresponding `Object` providers.

| Type in either release namespace | 3.53.0 | 3.54.1 |
| --- | --- | --- |
| `Backup` | 72 bytes, `pDest` at 8 | 80 bytes, `zDestDb` at 8, `pDest` at 16 |
| `P4` | 16 arms including `i64 *pI64` and `double *pReal` | 14 arms |
| `VdbeOp` | Embeds 3.53.0 `P4` by value | Embeds 3.54.1 `P4` by value |

Both unions occupy 8 bytes and both instructions occupy 24 bytes on the
stock target. For example, instruction path `[6, 3]` follows `p4` to
`pI64` in 3.53.0 and to `pFunc` in 3.54.1. Select the release before choosing the ABI.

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
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ABI.Axioms
scripts/check-sqlite-abi.sh --pinned
scripts/check-sqlite-abi.sh --previous --pinned
```

The [probe](../../../scripts/check-sqlite-abi.sh) checks both source hashes,
then emits C assertions from the inferred Lean trees. Separate translation units include the
[header](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h)
and [amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c).
It checks sizes, alignments, offsets, type compatibility and incomplete tags.
The optional `--previous` run downloads the official
[3.53.0 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3530000.zip)
with curl and verifies SHA-256
`bf3733d7c71b3ab0f6fd8a9ea0052ad87fa037d94333e14ce09878ba3492c3b0`
before extraction with unzip. Each compiler checks 1,327 assertions for
3.54.1 or 1,331 for 3.53.0. Both runs check the build metadata and reject
references to the members absent in that release.
The probe also requires a size mismatch when `SQLITE_ENABLE_EXPLAIN_COMMENTS` adds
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
