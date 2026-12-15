# Typed struct layouts

Import [StructLayout.Thms](../../Silmaril/Prelude/StructLayout/Thms.lean).
The [executable examples](../../Silmaril/Prelude/StructLayout/Examples.lean)
cover packed and aligned headers, nested padding, a variable-length packet and
a reader. The builder uses the existing [ABI plans](layout-abi.md) and
[Blob image relations](formats/blob-sets.md).

## Describe the fields

```lean
open Silmaril Silmaril.StructLayout

structure Pair16 where
  tag : UInt8
  word : UInt16

def layout : Static Pair16 :=
  { fields := [Field.fixed "tag" Pair16.tag, Field.fixed "word" Pair16.word 2] }

def word : Getter layout Pair16.word := layout.getter ⟨1, by decide⟩

example (s : Pair16) (b : ByteArray) (h : layout.Valid s (Blob.ofBytes b)) :
    Blob.segment? word.fixedSpan b = some (Blob.bytes s.word) :=
  word.segment_bytes h
```

Each field has its own type, getter, image relation and executable
`Representative`. A `Blob.Bytes` provider supplies the representative
automatically. `Field.fixed` requires `Blob.Sized` on the field type.
`Field.abi` uses a profile and code with evidence that the widths agree.
`Dynamic` uses `Field.dynamic` and `Blob.DynSized`. Its field sizes depend
on the state, while field count, types and alignments stay fixed.

For fixed layouts use `L.plan` and `L.width`. For either mode use
`L.planFor s` and `L.byteLength s`. The plan tags are finite indices.
Names may repeat and empty fields retain their positions. The plan's
`fieldSet`, `paddingSet L.tailPad id` and `filledSet L.tailPad id` expose
finite offset sets. Tail rounding defaults to enabled. `L.packed` removes
outer alignment gaps and tail rounding.

## Select an interpretation

Use `Canonical L` or `Full L` to keep several profiles for the same state
type. To select a single interpretation directly on the state type, install
the following providers in order.

| Interpretation | Image and byte provider | Fixed size and laws | Dynamic size and laws |
| --- | --- | --- | --- |
| Canonical | `L.image`, `L.bytes` | `L.sized`, `L.canonicalStruct` | `L.dynSized`, `L.canonicalDynamicStruct` |
| Full | `L.fullImage`, `L.representative` | `L.fullSized`, `L.fullStruct` | `L.fullDynSized`, `L.fullDynamicStruct` |

`StaticStruct` and `DynamicStruct` certify the selected size, representative
and projection from every image. `L.encode` uses field representatives and
zeroes the outer gaps. `L.assemble_spec` permits any valid field images and
exact-length gap buffers. `L.repad_spec` changes only outer gaps.
A nested full field permits its own alternate images. A nested canonical
field requires its chosen bytes, including its zero padding.

`L.singleton_iff` characterizes uniqueness by absence of gaps **and** unique
field images. `L.fullPackedStruct` promotes such a fixed full interpretation
to `PackedStruct`, which extends `BlobLike` and `Blob.Sized`.
`L.packedStruct` needs only the gap proof for an already canonical image.
The optional [morphisms](../../Silmaril/Prelude/StructLayout/Morphisms/Thms.lean)
preserve membership on inclusion and reflect it on normalization.

## Recover bytes or values

`Getter.image_iff` identifies the possible slices of full images with the
field's entire image set. `Getter.readBoth` gives the same read on every
image for a `BlobLike` field. With a matching decoder, `decode_encode`
recovers the getter from the chosen encoding and `decode_valid` works on
all full images of a struct when the projected field has `Blob.Bytes`.

`L.repad_self` reconstructs any exact-length buffer from all its slices.
Recovering a state also requires a `Reader L` with field decoders and a
left inverse for the getters. A static reader gives a `Blob.Decoder`.
Dynamic decoding requires a known plan. The reader checks total length.
It makes no claim to discover boundaries or reject every invalid input.

## Verify

Run in Bash with the pinned toolchain. [Kernel replay](compiler-explorer.md#kernel-replay-driver)
checks each stored module on top of its imports.

```sh
set -e
lake --wfail build +Silmaril.Prelude.StructLayout.Axioms
export LEAN_NUM_THREADS=1
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.StructLayout Silmaril.Proofs.Prelude.StructLayout"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```
