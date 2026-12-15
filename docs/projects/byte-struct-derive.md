# Byte layouts from Lean structures

Import [Derive](../../Silmaril/Prelude/ByteStruct/Derive.lean) where you declare
a record. The generated definitions and proofs use the ordinary
[typed layout](struct-layout.md) and [field codec](byte-struct-codecs.md) APIs.

```lean
module
public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
@[expose] public section
open Silmaril

@[bytestruct]
structure Header where
  tag : UInt8
  count : UInt32

example (s : Header) :
    Header.getter.count.read? () (Header.layout.encode s) = some s.count :=
  Header.getter.count.read_encode s
```

The default uses Linux x86-64 System V Rust scalar sizes and alignments
with little-endian integer codecs. Fields stay in declaration order.
This defines a wire layout independently of Lean object storage and gives no
guarantees about Rust's unspecified `repr(Rust)` field order.

| Attribute option | Effect |
| --- | --- |
| `layout=profile` | Selects `ByteStruct.Alignment profile T` for each field type `T`. Widths come from the codecs. Use parentheses around compound terms. |
| `packed` | Sets outer alignments to one and removes tail rounding. Nested records keep their own images. |
| `dynamic` | Requests value-dependent lengths, including for abstract parameters. Selection is automatic for known variable fields such as `ByteArray`. |

`Header.layout` supplies placement, encoding and validity. `Header.field.count`
is a finite index. The typed `Header.getter.count` exposes the span and field
projection. Use `.read_valid h` for **any** valid buffer when the field has
singleton bytes and a decoder. A field read checks its own slice only.
Dynamic reads take a state determining the boundaries in place of `()`.
Whole-record reconstruction needs a separate `StructLayout.Reader`.

A fixed record gets `HasLayout`, `StaticStruct` and `Blob.Sized`. A variable record gets
`DynamicStruct` and `Blob.DynSized`. Padding is unconstrained in the full
image. Encoding chooses zeroes for outer gaps and each field's representative.
Singleton fields with provably gapless placement get `Blob.Bytes`, and fixed
ones also get `PackedStruct`. Natural fixed layouts are checked by reduction.
Dynamic layouts qualify when packed or when all alignments reduce to one.
Otherwise the full relation remains in force.

## C records and alternate ABIs

```lean
@[c_struct]
structure Stamp where
  tag : UInt8
  serial : UInt64

def i386 := Stamp.byteLayoutAt ScalarABI.Target.i386SysV rfl
def compact (s : Stamp) : StructLayout.Canonical i386.packed := ⟨s⟩
```

`Stamp.record` describes C type IDs. `Stamp.defaultLayout` uses x86-64 System V
unless `layout=profile` selects another default. `Stamp.layout abi` accepts
any `ABI.Aligned abi ScalarABI.CScalar`, including a custom table.
For another vocabulary of IDs, use `(Stamp.record.map code).layout abi`.
`CLayout.Record.layout_map` proves layout equality if the translation
preserves each leaf's size and alignment.
`CLayout.Ranked .long Int64` makes a C rank explicit. A concrete field
without a fixed codec yields geometry only. Use [C layout trees](layout-trees.md)
for named traversal via `treeOf Stamp` or `treeIn abi Stamp`. Both
attributes reject an existing default when deriving fixed geometry.

`@[c_struct]` checks the default and ABI-generic trees separately. When a
shape reduces to a product of leaves, including nested structs, it generates
the corresponding [conjunction evidence](layout-families.md#tree-projections).
An unknown shape may need a proof. An embedded union requires an arm choice
when flattening to a single struct.

`Stamp.byteLayout` uses the default. `byteLayoutAt abi widths` requires
equality of the ordered codec and ABI width lists. Use `rfl` when they
compute to the same numbers. `geometry` and `width_eq` certify the effective
field list and total size. Their `At` variants and `getterAt.serial abi widths`
work on the alternate schema.

**Nested records need an additional check.** `layout abi` recomputes C
geometry recursively. `byteLayoutAt` changes outer placement only and
calls the same field encoders. Even equal aggregate width and alignment
can hide a moved inner field. Compare `T.record.fieldStorage fromAbi`
with `T.record.fieldStorage toAbi` using `==`. This compares direct
widths and recursively records each descendant's size and effective
alignment. It assumes the field codecs already implement the starting
geometry and says nothing about changes in scalar interpretation.

The [nested regression](../../Silmaril/Prelude/ByteStruct/Examples.lean)
uses a 24-byte inner record aligned to 8 on both SysV and Win64.
Its count follows C `long` at byte 8 on SysV and byte 4 on Win64.
`SysVOuter.byteLayoutAt Target.win64 (by decide +kernel)` still writes the count at byte 8.
To switch recursively, declare `WinInner` with
`@[c_struct layout=Target.win64]` and `CLayout.Ranked .long Int32`.
Use `WinInner` as the field of a Win64 outer record. The example’s
`toWin64?` rejects a `long` outside the signed 32-bit range. The new encoder
writes the count at byte 4.

The default `Stamp` occupies 16 bytes, `i386` occupies 12 and `i386.packed`
occupies 9. Wrap the value in `Full L` or `Canonical L` to use another
layout without changing global instances. A nested wrapper uses the
alignment of its selected schema. For one layout,
[inclusion and normalization](../../Silmaril/Prelude/StructLayout/Morphisms/Thms.lean)
preserve and reflect image membership respectively. Changing layouts can
change the bytes even when the underlying value is unchanged.

## Parameters and checks

Direct fields must be independent of earlier values. A parent subobject
occupies one field. Recursive structures and proof fields are rejected.
The generator specializes universe parameters to zero. Unresolved field
providers involving ordinary parameters become instance assumptions. An
abstract packed field requires `Blob.Bytes` in the absence of a known
representative. Polymorphic C fields can use `ByteStruct.CWidth`.

Derivation rejects an existing `CLayout.HasType`, `Blob.Image` or
`ByteStruct.Alignment profile` when it would install another instance
for that same role. Geometry-only derivation leaves byte providers and
alignments alone. The checks use Lean instance synthesis under the
parameters and field assumptions available at each step. A specialization,
an extra assumption or an instance introduced later can still create overlap.

See the [executable examples](../../Silmaril/Prelude/ByteStruct/Examples.lean)
and [diagnostics](../../Silmaril/Prelude/ByteStruct/Diagnostics.lean).
Build, audit and replay with the pinned toolchain.

```sh
set -e
lake build --wfail +Silmaril.Prelude.ByteStruct.Axioms +Silmaril.Prelude.ByteStruct.Diagnostics
for part in Defs Thms Derive Examples Diagnostics Axioms; do
  SILMARIL_REPLAY_MODULE=Silmaril.Prelude.ByteStruct.$part \
    lake env lean tools/compiler-explorer/Replay.lean
done
```
