# Byte strings and languages

The four types in [Blob.Set.Defs](../../../Silmaril/Prelude/Blob/Set/Defs.lean)
store a predicate `byteSet : ByteArray → Prop`. The refinements carry proofs
about that predicate. Compiled code retains neither a buffer nor a membership
test.

| Type | Possible byte strings | Native image law |
| --- | --- | --- |
| `BlobSet` | Any set | Membership |
| `Blob?` | Zero or one | `Blob.IsAtom` |
| `Blobs` | One or more | `Blob.HasImage` |
| `Blob` | Exactly one | Identity evaluator |

`Blob.ofBytes` makes a singleton. Its inverse `Blob.out` is noncomputable.
`out_ofBytes`, `ofBytes_out`, `ofBytes_inj` and `out_inj` preserve exact
equality of bytes. Existing `Erased ByteArray` values transfer by
`Blob.ofErased` and `Blob.toErased`, which are inverse without computing
the bytes. For executable access, require `Blob.Bytes S`.

## Refinements and images

Each refinement coerces to its underlying `BlobSet`.
[Blob.Set.Thms](../../../Silmaril/Prelude/Blob/Set/Thms.lean) lets a language
refine to `Blob?`, `Blobs` or `Blob` given an atomicity, existence or
canonicality proof. An optional blob needs only existence to refine further.
An inhabited language needs only uniqueness. These conversions preserve the
predicate by construction. `Blob?.ofOption` and `Blob?.toOption` are
inverses. The latter uses classical choice because emptiness of the
predicate is generally undecidable.

`BlobSet.images s` collects the represented bytes of any carrier.
`images_eq_iff` identifies equality of those languages with heterogeneous
`Blob.ImageEq`. With a canonical evaluator, `images_canon` identifies
that language with the singleton of `Blob.toBlob s`.

## Coercions and preservation laws

[BlobLike](../../../Silmaril/Prelude/Blob/Defs.lean) extends the selected
`Canon Blob S` and supplies a direct, low-priority `CoeTC S Blob`.
`Blob.Bytes S` supplies `BlobLike S` automatically. With a bare
`Blob.Canon S`, `Blob.toBlob s` works directly. To opt into coercion
syntax use `letI : BlobLike S := BlobLike.ofCanon`. There is no inverse
global instance from `Canon` to `BlobLike`. The coercion between blobs
themselves is the identity.

`Blob.coe_eq_toBlob` identifies the induced coercion with the canonical
evaluator. `Blob.toBlob_eq_ofBytes` relates independently supplied abstract
and executable providers of the same image relation.

Lean selects a `CoeT S s Blob` when it elaborates a cast at `s`. An
independent `Coe S Blob` can override the default regular coercion.
A `CoeDep S s Blob` can override the cast for one input while leaving
the regular coercion unchanged. Choose the certificate for the operation
your theorem uses.

| Operation | Required agreement | Equation |
| --- | --- | --- |
| `CoeTC.coe` across all inputs | `Blob.CoeAgrees S` | `Blob.CoeAgrees.coe_eq s` |
| The cast `(s : Blob)` selected at one input | `Blob.CoeAgreesAt s` | `Blob.coe_eq_toBlob_at s` |

For the regular cast, `Blob.CoeAgrees.toAt` supplies the second law
automatically. Its result is indexed by the application of that particular
regular coercion. A different result from a dependent override cannot
inherit the certificate. To certify an independent coercion, prove image
membership at every input with `CoeAgrees.of_image`, or at just the selected
input with `CoeAgreesAt.of_image`.

```lean
open Silmaril

example {S : Type} [Blob.Image S] [Blob.Canon S] (s : S)
    [CoeT S s Blob] [Blob.CoeAgreesAt s] : (s : Blob) = Blob.toBlob s :=
  Blob.coe_eq_toBlob_at s
```

See the [regular and dependent override tests](../../../Silmaril/Prelude/Blob/Algebra/Examples.lean).

[Blob.Algebra.Thms](../../../Silmaril/Prelude/Blob/Algebra/Thms.lean)
provides `PreservesAppend`, `PreservesMul`, `PreservesEmpty` and
`PreservesOne` in the `Blob` namespace. Their `map_*` equations concern
`toBlob`. The corresponding `coe_*` equations use the induced coercion.
None of these laws implies that the encoding is injective. A serialized
SQL value still needs an explicit codec to distinguish its encoding from
its storage class.

## Operations and orders

| Operation | `Blob` | `BlobSet` |
| --- | --- | --- |
| `∅` | Empty byte string ε | No strings |
| `1` | ε | Singleton language {ε} |
| `*` and `++` | Concatenation | All pairwise concatenations in order |
| `≤` | Unsigned lexical order | Inclusion |

[Blob.Language.Thms](../../../Silmaril/Prelude/Blob/Language/Thms.lean)
proves that the product distributes over union and that the empty language
annihilates the product. `BlobSet.star` admits any finite number of factors.
`star_unfold` and `star_le` give the unfolding and induction rules.
Zero repetitions are always permitted, so `star ∅ = 1`.

[Blob.Order.Thms](../../../Silmaril/Prelude/Blob/Order/Thms.lean) uses the
same byte comparison as `Blob.memcmp`. The first differing byte decides
the order. A proper prefix sorts first.

Import [Blob.Mathlib.Thms](../../../Silmaril/Prelude/Blob/Mathlib/Thms.lean)
for `Monoid Blob`, `Monoid BlobSet`, `LinearOrder Blob`, `PartialOrder
BlobSet` and `Blob.singletonHom : Blob →* BlobSet`. `Blob.toBlobHom S`
packages a carrier's multiplicative and unit laws. The lightweight headers
work independently of Mathlib.

## Checks

Run in Bash with the pinned toolchain. The
[replay driver](../compiler-explorer.md#kernel-replay-driver) runs the
same kernel check in a fresh process per module. This avoids a crash
in the pinned multi-module checker.

```sh
set -e
lake --wfail build +Silmaril.Prelude.Blob.{Algebra,Language,Mathlib}.Examples \
  +Silmaril.Prelude.{Image,Header}.Axioms +Silmaril.Prelude.Framing.Examples \
  +Silmaril.{Formats.Blob,Formats.JsonWire.Image,Machine.Memory.Blob,Semantics.Page.Blob}.Examples
export LEAN_NUM_THREADS=1
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.Blob Silmaril.Proofs.Prelude.Blob"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```
