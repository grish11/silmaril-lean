# Where does the next value end?

Import [`Silmaril.Prelude.Framing.Thms`](../../../Silmaril/Prelude/Framing/Thms.lean).
For any [image relation](value-images.md), `Valid S v` means that some state of
type `S` has image `v`. A value can be valid even if several states represent it.

## One boundary

`Blob.ValidPrefix S input n` is a proposition class. The input can be any
`BlobLike` carrier, including an erased `Blob` with no executable bytes.
The length must fit its canonical blob, and the first exactly `n` bytes
must be valid. The remaining bytes are unrestricted.
`validPrefix_iff_segment` gives the equivalent checked read.
`validPrefix_congr` and the witnesses' `transfer` theorems preserve boundaries
between carriers with equal blob observations.

* `MinPrefix`, `MaxPrefix` and `UniquePrefix` each inherit validity directly.
  A unique length is both minimum and maximum.
* `MinPrefixes S`, `MaxPrefixes S` and `UniquePrefixes S` promise the
  corresponding witness **if** there is a valid prefix. The first two have
  default instances because the candidate lengths are bounded. The third is
  equivalent to `PrefixFree S`. Only the instance from prefix freedom is
  registered.
* `PrefixFree S` allows at most one valid length on **every** input.
  [`Sized S`](blob-sizes.md) implies this. `DynSized S` only fixes length per
  state. Even a supported fixed width can have invalid byte patterns.

```lean
import Silmaril.Prelude.Framing.Thms

open Silmaril.Blob

example {T : Type} [Image T] [Silmaril.BlobLike T] (b : T) (n : Nat)
    (h : ValidPrefix UInt16 b n) :
    UniquePrefix UInt16 b n := h.unique

example (xs : List UInt16) : Framed .unique xs (sequenceBytes xs) :=
  (framed_iff_list_image (by decide)).2 (listSpec xs).mem
```

Appending bytes preserves candidates within the old bounds and preserves a
minimum. It can add a longer candidate. A maximum or a unique boundary in
isolation can therefore change. Prefix freedom rules out such a change.

## Exact lists

`Framed policy xs input` selects a boundary on **each remaining suffix**.
The head state must represent those bytes. The chosen length must be positive,
so a shortest choice of zero blocks that step. Only the empty list consumes
empty input, and it cannot leave trailing bytes.

`Shortest.mk xs` and `Longest.mk xs` have partial blob image relations.
For self-delimited elements, use `letI := uniqueListImage S` to work with
`IsImage` on a plain `List S`. The local instance needs no fixed width.
For example, a packed list of positive, prefix-free codewords has this image.

```lean
example {S : Type} [Image S] [PrefixFree S]
    (pos : ∀ {x : S} {v}, IsImage x v → 0 < length v)
    (xs : List S) (b : ByteArray) (h : sequenceImage xs (ofBytes b)) :
    letI := uniqueListImage S
    IsImage xs (ofBytes b) :=
  uniqueListImage_iff.2 ((framed_iff_sequenceImage pos).2 h)
```

Outside that expression the global `List S` instance remains the packed image
supplied by `Sized S`. The [examples](../../../Silmaril/Prelude/Framing/Examples.lean)
use the local instance on a one-byte packet followed by a two-byte packet and
compare the two interpretations for any positive fixed width.

Every frame gives a packed `sequenceImage`. With `BlobLike S` this gives
exactly the blob `concat (xs.map toBlob)`. The converse holds for a prefix-free
language with positive image lengths. In particular, `framed_iff_list_image`
proves agreement with the plain list instance for positive fixed widths.
Packing allows zero-width elements even though byte-driven framing cannot
consume them. `Framed.eq_of_injective` requires a separate proof that states
sharing a blob are equal. The API supplies no decoder.

For the words `a`, `aa` and `ab`, shortest reads `aa` as two words and
longest as one. On `aab`, longest consumes `aa` and gets stuck on `b`,
even though packing `a` and `ab` produces those bytes. The
[checked examples](../../../Silmaril/Prelude/Framing/Examples.lean) also
prove prefix freedom for packets whose first byte gives the payload length.

## Local list providers

With `Bytes S`, prefix freedom and positive element sizes, `uniqueListBytes`
runs `sequenceBytes`. Its certificate `uniqueListSpec` proves these bytes
are the list's sole image. This gives `Valid (List S) (ofBytes (bytes xs))`
via `Silmaril.Valid.of_image (Bytes.spec xs).mem`.

```lean
example {S : Type} [Image S] [PrefixFree S] [Bytes S]
    (pos : ∀ x : S, 0 < (bytes x).size) (xs : List S) : ByteArray × Nat :=
  letI : DynSized S := DynSized.ofBytes
  letI := uniqueListImage S
  letI := uniqueListBytes S pos
  letI := uniqueListDynSized S pos
  (bytes xs, byteLength xs)
```

If the elements already provide `DynSized S`, use their existing lengths and
pass `∀ x : S, 0 < byteLength x` to `uniqueListDynSized`. It sums those lengths
without concatenating bytes. It also works alone with `uniqueListImage S`
when elements have several possible representations and no executable byte
provider. Both list providers are local choices.

## Checks

Run with the [pinned toolchain](../../../lean-toolchain).

```sh
lake --wfail build +Silmaril.Prelude.Framing.Examples +Silmaril.Prelude.Image.Axioms
lake env leanchecker Silmaril.Prelude.Framing Silmaril.Proofs.Prelude.Framing
```
