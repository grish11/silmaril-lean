# Byte widths and bit patterns

Import `Silmaril.Prelude.Blob.Bytemuck.Thms` for the full API in
`Silmaril.Blob`, or `Silmaril.Prelude.Blob.Sized.Thms` for lengths and
packed representations. Build the examples and their dependencies with
`lake --wfail build +Silmaril.Prelude.Blob.{Sized,Bytemuck}.Examples`.

## Length without a unique image

`DynSized S` supplies an executable `byteLength s` and certifies
`HasLen s (byteLength s)`. Every state admits at least one image, and
every such image has that length. `Sized S` uses one `width S` for all
states and gives a dynamic instance. `hasLen_width s` certifies the fixed
width and works by instance search even for a literal width such as 2 for
`UInt16`. A relation with different possible
lengths for the *same* state can still use the following predicates.

* `SizeSupport S n` means some image of some state has length `n`.
  For fixed width, this is equivalent to `Nonempty S ∧ width S = n`.
* `SizeBound S k` requires every realized length to be **strictly less**
  than `k`. For example, a byte has bound 2. An empty carrier has bound 0.

These are ordinary propositions. The relation determines the set of
sizes, and a carrier can satisfy many bounds. No instance search or
decision procedure for membership is required.

## Packed representations

Unsigned 8-, 16-, 32- and 64-bit integers use little-endian bytes.
Products concatenate fixed-width fields in order with no automatic
alignment. A vector of length `n` has width `n * width S`. A list
of fixed-width elements has dynamic length `xs.length * width S`.
These relations admit independent choices of each component's image.
They have executable byte providers when all components do.

For abstract `BlobLike` elements, opt in with `pairCanon`, `vectorCanon n`
or `listCanon`. These noncomputable constructors leave the global executable
instances untouched. For example, use `letI : BlobLike (List S) := listCanon`
in a proof. `listCanonImage` and `vectorCanonImage` also certify `Catenates`
directly. When both providers exist, `toBlob_eq_ofBytes` identifies their
observations and `catenates_iff_bytes` uses the caller's chosen evaluator.
See the [inference and coherence examples](../../../Silmaril/Prelude/Blob/Sized/Examples.lean).

`sequenceBytes` concatenates the encoded chunks in order. The kernel
reduces `concatBytes` as a right fold. The compiler uses a left fold by
`concatBytes_eq_concatBytesFast`, appending each new chunk to the growing
buffer and avoiding repeated copies of the accumulated suffix.

For example, `UInt16 × Padding 3` occupies five bytes even though its
last three bytes are unconstrained. A list of such records has a known
length without choosing those padding bytes. With positive element
width, `list_count` recovers the count by division. With width zero,
both the empty list and a singleton have zero bytes. Recovering the
count requires external information. Lists of dynamically sized elements
need an explicit framing convention, such as a length prefix per element.
There is no automatic packed instance for those lists.

## Fixed-width laws

These logical analogues of [bytemuck](https://docs.rs/bytemuck/) concern
the chosen byte image. They give no guarantees about Lean's native
layout, aliasing, alignment, or the safety of pointer casts.

| Law | Meaning |
| --- | --- |
| `NoUninit` | Each state's entire image is determined. Fixed sizing already guarantees existence. |
| `ConstantPadding` | The positions at which two images of the same state can differ are state-independent. This allows correlated choices of bytes. |
| `AnyBitPattern` | Every blob of a supported length is an image of some state. |
| `Zeroable` | Some state admits the all-zero blob of the declared width. |
| `Pod` | An executable `Bytes` provider and `AnyBitPattern`. |
| `Contiguous S I rank` | An image-preserving bijection onto the codes of an integer carrier in a nonempty inclusive interval. Both the integer interpretation and the byte encoding of that carrier must be injective. |

Packed products and vectors inherit `NoUninit`, `Zeroable` and
`ConstantPadding` from the corresponding component law alone. Uniqueness
uses the component images, and `append_zero` combines all-zero witnesses.
A position varies exactly when it varies within its field. These arguments
need neither executable providers nor full bit-pattern coverage.
`Padding 0` has the unique empty representation.

Coverage alone is vacuous on empty carriers, so deriving `Zeroable`
from coverage requires nonemptiness. `Padding 1` covers every one-byte
pattern but fails `NoUninit`. Products and vectors preserve coverage
by splitting the blob at field boundaries. The proof also handles
padding, zero-width fields and empty vectors.

All four unsigned integer types and `FixedBytes n` satisfy `Pod`, as do
products and vectors of those types. For each wider integer, coverage
follows from representing two half-width integers in one word with the
low half first. The `Contiguous` instance for `UInt8` uses the interval
0 through 255. `Contiguous.width_eq` proves equal widths and
`Contiguous.provider` explicitly transfers the executable encoder.

Neither `Bytes` nor `Pod` requires distinct states to encode differently.
Surjectivity gives a logical witness, without providing an executable
decoder. No interval instance is supplied for the wider integers.
