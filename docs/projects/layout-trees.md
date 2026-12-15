# C layout trees

Use [the tree classes](../../Silmaril/Prelude/LayoutTree/Defs.lean) to inspect
C storage without a value, image or codec. Import
`Silmaril.Prelude.LayoutTree.Thms` for traversal and its laws.

| Query | Provider | Result |
| --- | --- | --- |
| `treeOf T` | `HasLayoutTree T ι` | A tree whose layout equals `layoutOf T` |
| `treeIn abi T` | `HasLayoutTreeIn abi T ι` | A tree whose layout equals `layoutIn abi T` |
| `LookupLayoutTree.tree? T` | `LookupLayoutTree T ι` | Optional default tree |
| `LookupLayoutTreeIn.tree? abi T` | `LookupLayoutTreeIn abi T ι` | Optional profile-specific tree |

Lean infers the leaf vocabulary `ι`. A low-priority instance resolves
`CLayout.HasType T` under any profile for C scalars. The default fallback
uses x86-64 Linux System V. [`@[c_struct]`](byte-struct-derive.md) also
retains the declared member names, including in nested records.
`layout=profile` selects the default. An explicit query applies its own
profile throughout the object.

A different vocabulary can include nominal IDs, pointer targets or function
signatures. Supply a layout instance, a tree and the proof `layout_eq`.
See [Batch](../../Silmaril/Prelude/LayoutTree/Examples.lean) for two
distinct pointer IDs with identical storage. Total providers enable partial
lookup. For incomplete types provide only partial instances returning
`none`. No conversion from a partial provider to a total one is installed.

## Find a leaf or select one variant

```lean
module
import Silmaril.Prelude.LayoutTree.Thms
meta import Silmaril.Prelude.LayoutTree.Thms
open Silmaril LayoutTree ScalarABI

def payload : CLayout.Ty CScalar :=
  .record .union false 2 [.leaf .long, .array (.leaf .unsignedChar) 3].get

def items := resolve Target.x86_64SysV (.array payload 2)

#guard (items.leafAt? [1, 1, 2]).map (·.offset) == some 10

-- Use the long in item 0 and the three bytes in item 1.
def view := items.select? fun path => if path == [1] then 1 else 0
#guard view.map (fun s => s.fields.map (·.offset)) == some [0, 8, 9, 10]
#guard view.map (·.layout.size) == some 16
```

The path `[1, 1, 2]` means item 1, union arm 1, byte 2.
`leafAt?` follows declaration and array indices without expanding an
array. The returned path also includes names, record kinds and packing.
Repeated names and coincident offsets remain distinguishable.
`select?` asks for an arm at the path **to each visited union**. An
invalid arm rejects the selection. An empty union has no selection.
An empty struct has one empty selection.

[C placement](formats/c-layout.md) computes the enclosing size, alignment
and offsets before any arm is chosen. Packing reduces the effective
alignment of direct members to one. Nested padding and array stride
remain intact. A flattened field retains its intrinsic storage, so its
offset in a packed object may be unaligned. Choosing a smaller arm leaves
the enclosing storage unchanged. Geometry alone does not identify an active
arm, justify a pointer dereference or validate a byte representation.

## Families and normal forms

For type queries, see [bounded layout families](layout-families.md).
`dnfOf` and `dnfIn` work on every total tree. `conjOf` and `conjIn`
require evidence of a union-free declaration, even inside empty arrays.
Concrete `@[c_struct]` declarations generate it when the shape check succeeds.

- `resolve abi ty` interprets a `CLayout.Ty ι`. `resolve? abi ty` accepts
  a partial profile and rejects any unresolved leaf, including the element
  of a zero-length array. `resolveFamily` works on an arbitrary ID type.
  `ofRecords` handles a bounded `CLayout.Family` with varying field counts.
- `Tree.record` takes indexed members. `Tree.ofList` takes them in list
  order. `Tree.named` adds metadata without changing geometry.
- [`Conj`](../../Silmaril/Prelude/LayoutTree/Normal/Defs.lean) contains
  ordered products. `General` admits nested alternatives. `DNF` is a
  family of conjunctions with an arbitrary index type. `ofFn`, `ofList`
  and `singleton` give bounded, list and single-struct unions.
- [`Tree.flatten`](../../Silmaril/Prelude/LayoutTree/Traversal/Defs.lean)
  returns a `TopUnion` indexed by `Choice t.general`. Each product member
  makes its own choices. `select` flattens one typed choice, and
  `FlatStruct.singleton` embeds a positioned struct as a one-arm union.
  No operation needs a list of all combinations. Materializing one
  selection still visits all of its array elements.

The [laws](../../Silmaril/Prelude/LayoutTree/Thms.lean) connect these views.
`resolve_ty` recovers the original C description. `General.dnf_exact`
proves equality of the possible ordered leaf lists. `Choice.choose?_arm`
recovers each typed selection from its arm numbers. `Tree.select?_spec`
proves that a successful selection keeps the original storage. Its leaves
lie within the root, occur in order, never overlap and have distinct paths
that recover the original leaves.
Arbitrary manually constructed flat lists do not carry those guarantees.

## Verify

Run in Bash with the pinned toolchain. The C probe checks a packed nested
lookup against compiler offsets. Kernel replay checks each named module
on top of its compiled imports.

```bash
set -e
lake build --wfail +Silmaril.Prelude.LayoutTree.Axioms \
  +Silmaril.Prelude.ByteStruct.Axioms +Silmaril.Prelude.ByteStruct.Diagnostics
tests/formats/c-layout/check.sh
export LEAN_NUM_THREADS=1
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.LayoutTree Silmaril.Proofs.Prelude.LayoutTree"
targets+=" Silmaril.Prelude.ByteStruct.Thms Silmaril.Prelude.ByteStruct.PrivateImport"
targets+=" Silmaril.Prelude.ByteStruct.Derive Silmaril.Prelude.ByteStruct.Examples"
targets+=" Silmaril.Prelude.ByteStruct.Diagnostics Silmaril.Prelude.ByteStruct.Axioms"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean -DwarningAsError=true "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean -DwarningAsError=true "$driver" <<<"$modules"
```
