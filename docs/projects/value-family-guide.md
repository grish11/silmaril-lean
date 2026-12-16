# Reading and rebuilding reflected values

Use [value families](value-families.md) to work with Lean values and
[C reflection](c-reflection-guide.md) to inspect their selected storage.
A descriptor `F : Fam` selects a tag type `Tag F` and a payload type
`El F t` for each tag. One `FamilyClass Fam` interprets every value of
`Fam`. Two families can share tags while giving them different
payload types and metadata.

## Project a field and reconstruct a record

The [Linux provider](formats/libc-reflection.md) uses `@[c_struct]`.
Its generated `FieldFamily` works with the original record and a generic
[CStruct](value-family-cstruct.md). Spell out the tag when Lean cannot infer a constructor through
`Tag F`.

```lean
module
import Silmaril.Prelude.LibC.Linux.Defs
import Silmaril.Prelude.ValueFamily.CStruct.Index

open Silmaril ValueFamily LibC.Linux
abbrev F := FutexWaitv.FieldFamily

example (x : FutexWaitv) :
    project F FutexWaitv.FieldTag.uaddr x = x.uaddr := rfl

example (x : FutexWaitv) :
    x[fieldKey F FutexWaitv.FieldTag.uaddr] = x.uaddr := rfl

example (x : FutexWaitv) :
    let e := CStruct.iso ScalarABI.Target.i386SysV F FutexWaitv
    (e.toFun x).get FutexWaitv.FieldTag.uaddr = x.uaddr ∧
    e.invFun (e.toFun x) = x :=
  ⟨rfl, Product.assemble_project x⟩

local instance : Uniform KernelTimespec.FieldFamily Int64 := ⟨KernelTimespec.fieldTypes_eq⟩

example (x : KernelTimespec) :
    (CStruct.of ScalarABI.Target.x86_64SysV KernelTimespec.FieldFamily x)[1] = x.tv_nsec := rfl
```

`Intersection` gives every projection. The `fieldKey` expression needs
only the selected `ProjectField`. The isomorphism uses `Product`,
which accepts every tuple and proves both inverse laws. It
copies values. It makes no claim about i386 kernel compatibility.
A [record with a proof field](../../tests/formats/value-family/ValueFixture.lean)
can have projections without a total constructor. Use `PartialProduct`
when a checked constructor rejects inadmissible tuples.

`KernelTimespec` has two fields of type `Int64`. The
[generated proof](byte-struct-derive.md) supplies `Uniform` locally.
With `CStruct.Index` imported, `[1]` selects the second field in
declaration order. Use `(fieldView F x)[i]` for a uniform family on a
carrier that does not select the family itself.

## Choose an interpretation

The [SQLite consumer](../../tests/formats/value-family/HeaderValues.lean)
defines one descriptor type `View`. Its three values select different
projections from the same raw header.

| Descriptor | Tags | Payload |
| --- | --- | --- |
| `View.octets` | 23 header fields | Exact bytes, with width determined by the field |
| `View.numbers` | The same header fields | Unsigned integer |
| `View.page` | `Fin 1` | Unsigned page-size code |

`OrderedFamilyClass View` supplies a count and inverse ordinal maps
for each descriptor. The page-size code is field 1 of `numbers` and
field 0 of `page`. It is the big-endian wire value, before the special interpretation of
1 as 65,536 bytes. The byte family also has a source span for each tag.
A `Push` in the consumer moves a selected field into the right arm
of `Pair View.page F` for an arbitrary `F : View`. These projections
do not construct a validated database header.

Use `x[fieldAt F i]` for an ordinal whose payload type depends on
`i`. Finiteness alone gives no declaration order. A [mixed argument
list](../../Silmaril/Prelude/ValueFamily/DescriptorExamples.lean) can use
`Positional` for a dense subset and labels for the remaining tags.

`SlotMap` checks declaration order, types and present labels.
`FieldLayouts.ofProviders` and `FieldTrees.ofProviders` reuse the
supplied typed dictionaries. The consumer proves that the resulting
`CStruct` has the original header layout and rejects a conflicting label.
For independent validation, [pin your own provider](c-reflection-guide.md#check-a-field-against-your-own-abi-provider).

## Combine or move values

The [importing tests](../../tests/formats/value-family/ValueImports.lean)
pair two readings labelled `value`. The left and right tags of
`Pair F G` remain distinct. `Pair.join` and `Pair.split` convert between
a tuple for the combined family and a pair of tuples. With fields of
types `UInt8` and `UInt64`, the combined record occupies 16 bytes on
x86-64 System V, 12 on i386 and 9 when packed. Pairing fields flattens
declaration order. Nesting whole records can retain internal padding.

| Operation | Direction of values |
| --- | --- |
| `Push F G` | Moves a tagged payload from F to G. |
| `Pull F G` | Reads a tuple for G to produce a tuple for F. |

Both [maps](value-family-algebra.md) send a tag of F to a tag of G. Their fibre maps run in opposite
directions. Use `Reindex` with equivalences of tags and payloads for
reversible changes. Check order, names and layout separately.

## Distinguish alternatives

A [generated union](formats/c-union.md) can retain the constructor of a
Lean value even when its C payload has no stored tag. `KnownArm` recovers
a payload given the arm used. `LawfulTag` requires every injected payload
to report the right arm. `Coproduct` additionally provides a two-sided
inverse with the dependent sum of payloads.

The consumer uses [ArmBundle.of](value-family-c-unions.md) to select the overlapping arms of
`Mark`. Both carry `UInt32`. The generic `ValueFamily.CUnion` has
four-byte storage on x86-64 System V. The explicitly tagged declaration
supplies `StoredTags` for its `UInt16` codes. A `TaggedUnion` with those
codes and natural alignment occupies eight bytes. Both retain the logical
choice. The consumer proves that no function of the payload bytes alone
can always tell `begin` from `finish`.

The fixture's [C declaration](c-names.md) `c_anonymous c_typedef = "mark_t"` refers to the outer
C struct. `cNameOf Mark.VariantFamily` agrees with `cNameOf Mark`.
The inner union gets no name. A C aggregate tag, a typedef, a logical
arm and a stored code are separate pieces of information.

For a [closed enum](c-enum.md), `CEnum.variant` gives declaration order.
`CEnum.sortedCodes` gives the strictly increasing list of integer codes.
The test declares 17 before −4 and checks that 252 does not wrap to −4.
The payload-bearing source does not acquire a closed enum inverse.

## Run the checks

```sh
tests/formats/value-family/check.sh --lean
RUSTUP_TOOLCHAIN=1.100.1 tests/formats/value-family/check.sh --pinned
```

The Lean check compiles with warnings as errors, audits transitive axioms
and replays the importing tests. The pinned check also replays the import
closure in a fresh kernel, checks the topic audits and runs the [C reflection suite](c-reflection-guide.md#run-the-checks).
