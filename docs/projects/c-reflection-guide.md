# Reflecting C declarations

Use [object layout](object-layout.md) for sizes, alignments and storage trees.
Reflection adds typed indices for source declarations. Start with the smallest
provider that answers your question. Imports below are relative to `Silmaril.`.

## From a member name to storage

| Query | Import | Evidence |
| --- | --- | --- |
| `CReflect.StructLike.fields T`, `CReflect.shapeOf T` | `Prelude.CReflect.Defs` | Ordered variants and fields with names and Lean types |
| `CReflect.bindingOf T`, `CReflect.bindingIn abi T` | `Prelude.CReflect.Projection` | Positions in the selected tree, paths, offsets and effective alignment |
| `CReflect.CTypeLike T ι`, `CReflect.CTypeLikeIn abi T ι` | `Prelude.CReflect.Typed` | Agreement with the captured child providers, including leaf IDs and nested geometry |
| `PointerMeta.Full T ι`, `PointerMeta.FullIn abi T ι` | `Prelude.PointerMeta.Full` | Agreement of storage policy, root and field classifications with those providers |

Each `Slots` has an `Index`, a `count` and inverse `toFin` and `fromFin`
maps. Names can repeat. A record has one semantic variant, even if a nested
union gives its storage tree several alternatives. Use `dnfOf` or `dnfIn`
for those choices and `conjOf` or `conjIn` when the tree contains only products.

The ordinary C default is Linux x86-64 System V. A declaration can select
another default. An explicit ABI resolves nested fields in that profile.
Packing weakens alignment along the path. Neither equal size nor positional
binding proves agreement with a child type. Typed agreement compares trees
without their display labels.

## SQLite in memory and on disk

Select the [release and build flags](formats/sqlite-abi.md) before choosing
the ABI. In stock 3.53.4 and 3.54.1 the fourth arm of `VdbeOp.p4` has the
same offset but a different pointer type. The [database file](databases/sqlite-file-format.md)
has a separate 100-byte header. Its page size occupies two big-endian octets
at offset 16. The encoded value 1 denotes 65,536 bytes.

```lean
module
import Silmaril.Formats.Sqlite.ABI.Reflection.Defs
import Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers
import Silmaril.Prelude.CReflect.Projection

open Silmaril SqliteABI CReflect
open Formats.Sqlite.File.Header (Raw)

example : (shapeOf V35304.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "i64 *") := rfl
example : (shapeOf V35401.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "FuncDef *") := rfl
example : Raw.Field.slots.type .pageSize = Vector UInt8 2 := rfl
example : ((bindingOf Raw).field (0 : Fin 1) Raw.Field.pageSize).offset = 16 := by decide +kernel
example : PointerFree Raw := pointerFree Raw
```

The complete [extension table](formats/sqlite-extension-abi.md) has its own
`Formats.Sqlite.ExtensionABI.Reflection.Defs` import. It leaves the header's
opaque handle incomplete.

## Deriving and inspecting declarations

The [fixture](../../tests/formats/c-reflection/ReflectFixture.lean) privately
imports the [struct](byte-struct-derive.md), [union](formats/c-union.md) and
[enum](c-enum.md) generators. Its [consumer](../../tests/formats/c-reflection/ReflectImports.lean)
uses the exported declarations.

- `T.reflectedFields T.field.name` supplies the field type and getter. Proof
  fields are erased.
- `T.reflectedArms` uses `T.variant` to split and reconstruct constructors.
  A fieldless arm uses `Unit`, a unary arm the field itself, and larger arms
  right-associated products. A tagged layout stores a separate discriminant.
- `CEnum.variant x` gives a declaration ordinal. `CEnum.codeAt T i` gives
  its integer code. For payload-bearing enums, `T.Tag` and `CEnum.Closed T`
  describe the stored discriminant. Erasure cannot recover a source payload.

## Pointer queries

Import `Prelude.PointerMeta.Shape`. For variant `v`, `PointerMeta.direct T v`
lists pointer slots. `indirect` lists fields containing pointers by value.
`either` combines both in declaration order. `unknown` lists unresolved
fields. A known pointer can coexist with unknown fields. An empty `either`
list alone cannot establish freedom. Use `pointerFree? T` for optional evidence
or `pointerFree T` to prove a closed `PointerFree T` goal by kernel reduction.

[Typed pointers](typed-pointers.md) separate declaration metadata from numeric
addresses. `PointerDecl.target? P` and `PointerDecl.nullable? P` can be unknown.
`TypedPtr T` uses a phantom target and a `UInt64` address. `NonNull` excludes
zero. `PointerIn abi P` checks the carrier width and pointer slot geometry.
On i386 the slot is four bytes, so use `TypedPtr T UInt32`. None of these
queries dereferences a target or proves memory safety, ownership or lifetime.

## Run the checks

```sh
tests/formats/c-reflection/check.sh --lean
RUSTUP_TOOLCHAIN=1.100.1 tests/formats/c-reflection/check.sh --pinned
```

The Lean check builds with warnings as errors, audits the fixture and consumers
and replays them over their imports. The pinned check also replays the import
closure in a fresh kernel and runs the [compiler probes](object-layout.md)
and real ELF and SQLite header checks. Native tests require Linux x86-64,
GCC, Clang, Python with SQLite, the SQLite development library, Docker and
network access. Cross-target layout checks do not execute foreign binaries.
