# Value images and reads

A disk sector, a buffer and a byte array can denote the same bytes. A cell can
denote a SQL integer. A codec can encode that cell as bytes on a separate
carrier. Choose the value type explicitly to specify which observation matters.

The APIs live in `Silmaril`. Import a topic's `Defs` for the data and
instances, or its `Thms` for the laws as well. The [library root](../../../Silmaril.lean)
re-exports these headers. The narrow imports require only Lean's `Init` and
other prelude modules.

| Start here | Use it for |
| --- | --- |
| [Images](#images) | Empty, ambiguous, partial and total interpretations |
| [Reads and blobs](#reads-and-blobs) | Checked memory operations, concatenation and serialization |
| [Byte widths and bit patterns](blob-sizes.md) | Fixed or dynamic widths, padding, packed products and vectors, coverage |
| [SQLite storage](#sqlite-storage) | Nullable projections, numbers, bare NULL and erased BLOBs |
| [IEEE 754 and SQL arithmetic](sqlite-arithmetic.md) | NaN, signed zero, overflow and comparison against SQLite |

## Images

[`Silmaril.Prelude.Image.Thms`](../../../Silmaril/Prelude/Image/Thms.lean)
uses `Image V S` with independent universes for values and states.
Its field `IsImage s v` is membership in a curried relation `S → V → Prop`.
This corresponds to `(s, v) ∈ R` for the scoped
[`S -|> V` notation](../../../Silmaril/Semantics/Accept/Rel/Defs.lean).
The prelude needs neither the higher region nor its notation.

| Proposition class | Condition |
| --- | --- |
| `NoImage V s` | No value belongs |
| `HasImage V s` | Some value belongs |
| `IsAtom V s` | At most one belongs, including the empty case |
| `IsCanon V s` | Exactly one belongs |
| `CanonImage s v` | The image is the singleton containing `v` |

`Canon V S` takes the selected `Image V S` as a parameter and proves
`IsImage s v ↔ v = canon V s`. Register `Image.ofFn f` and `Canon.ofFn f`
for a computed interpretation. A singleton proof by itself requires no
evaluator. There is no instance that runs classical choice to supply one.

[`Image.Partial.Thms`](../../../Silmaril/Prelude/Image/Partial/Thms.lean)
adds `NoImage` and `PartialCanon V S`. For an optional evaluator `f`,
register `Image.ofPartial f` and `PartialCanon.ofFn f`.
`canon? V s = none` means absence. A successful result certifies a singleton.
`Canon` implies `PartialCanon`. For an arbitrary relation, use
`Image.Optional.mk o` to give `none` no image and `some s` the images of `s`.
This opt-in wrapper avoids assigning absence semantics to all options.

`ImageEq V a b` compares image sets across carrier types, even if both
are empty. `ValEq V a b` also requires both to be singletons. With evaluators,
`valEq_iff_canon_eq` reduces the latter to equality of their results.

On one carrier, `Image.setoid V S` supplies an explicit setoid.
`ImageEqOn V D` is a partial equivalence relation by `.symm` and `.trans`,
with reflexive domain exactly `D`. Taking `D := IsCanon V` gives `ValEq V`.
For an existing setoid, `Image.Respects V S` means setoid equivalence implies
image equality, `Reflects` gives the converse and `Agrees` gives both.
Pass `(HasImage V)` as the last argument to restrict both endpoints to
states with at least one image. See the
[empty-image and universe examples](../../../Silmaril/Prelude/Image/Examples.lean).

## Reads and blobs

[`Silmaril.Prelude.Read.Thms`](../../../Silmaril/Prelude/Read/Thms.lean)
accepts any `ReadRange V W` (`V → W → Prop`). `ReadAt R v b` requires the
outputs of `R` at `v` and the images of `b` to be the same singleton.
There is no requirement on other inputs.

* `Read R a b` checks some image of `a`.
* `ReadAll R a b` checks every image. With none it holds for any `b`.
* `ReadBoth R a b` requires universal success and an inhabited input.

Several inputs may give the same answer. `ReadAll.valEq` compares the output
of a universal read with the output of any successful existential read.
[Examples](../../../Silmaril/Prelude/Read/Examples.lean) separate ambiguous
inputs, ranges and outputs.

[`Silmaril.Prelude.Blob.Thms`](../../../Silmaril/Prelude/Blob/Thms.lean)
specializes these APIs to a nominal singleton [byte language](blob-sets.md).
`Blob.ofBytes` preserves exact byte equality by `Blob.ofBytes_inj`.
`Blob.ofErased` accepts existing erased byte arrays. The value carries no
byte payload at runtime. Only logical operations use `Blob.out`.
To expose executable bytes, register `Blob.imageOfBytes f`
and `Blob.Bytes.ofFn f`, or certify an existing relation with `Blob.Bytes`.
The certificate is erased and `Blob.bytes` calls the provider.

`Blob.segment? span bytes` checks `span.start + span.length ≤ bytes.size`
before extracting that half-open interval. An empty span at the end succeeds.
Any overrun returns `none`. `Blob.readBoth_segment_iff` connects this check
to the abstract range `Blob.segment span`. See the
[sector and list-backed buffer](../../../Silmaril/Prelude/Blob/Examples.lean).

### Observation classes

Import [`Blob.Facts.Thms`](../../../Silmaril/Prelude/Blob/Facts/Thms.lean).
`Silmaril.BlobLike S` extends `Blob.Canon S` and induces a coercion.
`BlobLike? S` denotes a partial evaluator. `Blob.toBlob` and `Blob.toBlob?` make conversion
explicit. `Blob.valEq_iff_toBlob_eq` compares these observations without
assuming that equality of bytes determines carrier identity.

* `Blob.length`, `append` (also `++`) and `concat` compute logically on erased
  bytes. `Blob.zero n` represents `n` zero bytes. `Blob.zeros` and
  `concatBytes` construct concrete bytes.
* `HasLen s n` requires existence and the same length for **every** image.
  `IsEmpty s` means the singleton empty byte string. Absence fails both tests.
* `Appends a b c`, `IsPrefix` and `IsSuffix` require singleton observations.
  `Catenates xs c` combines a list of `BlobLike` inputs in order. For mixed
  carriers, put their `toBlob` results in one list. Raw concatenation provides
  no delimiter, padding or inverse.
* `Reads R a b` packages `ReadBoth` as a proposition class. Ranges stay
  relations so that one carrier can be read in many ways without instance search.
* `Memcpy` replaces a checked span using a snapshot of the source, even
  for overlapping slices. A successful copy preserves destination length.
  `Memchr` reports the first matching byte index or absence.
  `Memcmp` gives unsigned lexicographic order, including a length tie-break.
  `MemcmpAt` compares a common count from two offsets. Both spans must fit.
  The [examples](../../../Silmaril/Prelude/Blob/Facts/Examples.lean) use
  the corresponding executable tests on byte providers.

`Image.Satisfies s p` certifies a singleton satisfying `p`. For an atomic state
an existential witness suffices. For a total evaluator it reduces to a test
on the result. `Image.Appends` generalizes binary concatenation to any value
type with `Append`. Length has its own weaker law to support variable padding.

### Serialization

An explicit [`Blob.Codec V`](../../../Silmaril/Prelude/Blob/Codec/Defs.lean)
encodes a value. `codec.pack v` has type `Blob.Encoded codec`.
`Blob.Serialize codec v s` certifies the unique bytes of the serialized
carrier `s`. Losslessness requires the separate `Blob.Decoder` round-trip law.
The [codec examples](../../../Silmaril/Prelude/Blob/Codec/Examples.lean)
include a lossy encoding for which that law is impossible.

## SQLite storage

[`Silmaril.Prelude.SQLite.Thms`](../../../Silmaril/Prelude/SQLite/Thms.lean)
models the [SQLite storage classes](https://www.sqlite.org/datatype3.html#storage_classes_and_datatypes).
`SQLite.Value` has four tags with payloads `String`, `ByteArray`, `SQLite.Real`
and `Int64`. In `Value? := Option Value`, `none` denotes SQL NULL and is
itself a value. The four payloads and `Value` have canonical interpretations
in both types. `Value?` has the nullable identity interpretation.

Require `[SQLite.NullableAgrees S]` whenever code relies on the two
interpretations of `S` describing the same SQL observation. Two independent
evaluators certify only their own relations. The agreement law says
`IsImage s (some v) ↔ IsImage s v` for every SQL value `v`.
It permits NULL alongside other images in a nondeterministic relation.
With `[SQLite.Canon? S]`, `NullableAgrees.canon?_eq_none_iff` says the
result is NULL exactly when the non-null relation has no member at that state.
With both evaluators, `NullableAgrees.canon?_eq_some` gives
`canon Value? s = some (canon Value s)`.

The built-in pairs supply the law. To lift a custom non-null carrier
without introducing NULL images, register `nullableImage S`, `nullableCanon S`
(if an evaluator exists) and `nullableAgrees S`. An independently supplied
nullable relation needs its own `some_iff` proof. The
[cell examples](../../../Silmaril/Prelude/SQLite/Examples.lean) show the lift
and prove that a nullable BLOB adapter for an integer cell violates the law.

For kind `k`, `k.IsImage s x` tests the tag and payload together.
`k.CanonImage s x` excludes every other SQL value. `k.Image S` restricts
every member of the carrier's SQL relation to that kind. On a carrier with
`SQLite.Canon S`, the restriction is named `k.Canon S` and `k.value s`
extracts the payload. `k.projectImage S` and `k.projectCanon S` are explicit
typed dictionaries. A projection can hide other tags, so the converse
`k.canonOfProject` requires the fixed-kind proof. See the
[serialized integer and mixed-kind examples](../../../Silmaril/Prelude/SQLite/Examples.lean).

### Nullable projections

[`SQLite.Views.Thms`](../../../Silmaril/Prelude/SQLite/Views/Thms.lean)
provides `ValueLike` and `ValueLike?`, the non-null and nullable evaluators.
`TextLike`, `BlobLike`, `RealLike` and `IntegerLike` add a fixed-kind constraint
to the non-null evaluator. Their `?` versions provide optional payload
projections on atomic nullable interpretations. The capabilities can coexist.
Their **successful results** are disjoint by `Kind.kind_eq_of_some`.

For a canonical nullable carrier, the distinction matters in these cases.

| Hypothesis | Meaning of a failed projection |
| --- | --- |
| `k.Like? S` | SQL NULL or another tag |
| `k.OrNull S` | SQL NULL when `k.value? s` fails |
| `NumberLike? S` | SQL NULL when `number? s` fails. A number has exactly one successful integer or real projection. |

`NumberLike` guarantees a number at every state. `NumberLike?` admits both
numeric tags and NULL. `IsNull s` means the sole nullable image is NULL.
With agreement, this is equivalent to `NoImage Value s`. `BareNull` chooses
a representative, and `UniqueNulls` asserts that all NULL states are equal.
[Examples](../../../Silmaril/Prelude/SQLite/Views/Examples.lean) include a
metadata-bearing carrier with a bare NULL and several distinct NULL states.

`SQLite.BlobLike?` gives a typed SQL projection. `Silmaril.BlobLike?` gives
an erased byte projection. For `Value` and `Value?`, the latter uses
`storedBlob?`, succeeding only on the BLOB tag. A custom carrier can opt in
with `Image.ofPartial storedBlob?` and `PartialCanon.ofFn storedBlob?`.
A byte codec alone confers no SQL interpretation.

[`SQLite.AbstractValue`](../../../Silmaril/Prelude/SQLite/Abstract/Thms.lean)
erases just the BLOB payload. `Value.eraseBlob` and the noncomputable
`AbstractValue.restore` are inverses. Every abstract state denotes a
unique SQL value. There is no executable instance for recovering its erased bytes.

[Numeric expressions](sqlite-arithmetic.md) use the same binary64 type as the
[relational model](../../../Silmaril/Semantics/SQLite/Relational/Value/Defs.lean).
They distinguish IEEE arithmetic from SQLite's numeric promotion and NULL rules.
Arbitrary encoded text, collations and the full C API remain outside the prelude.

## Checks

From the repository root with the [pinned toolchain](../../../lean-toolchain),
run the following in Bash.

```sh
lake --wfail build +Silmaril.Prelude.{Image,Image.Partial,Read,Blob,IEEE754,IEEE754.Bits64,SQLite}.Examples \
  +Silmaril.Prelude.{Blob.Facts,Blob.Codec,Blob.Sized,Blob.Bytemuck,SQLite.Views}.Examples \
  +Silmaril.Prelude.Image.Axioms +Silmaril.Semantics.SQLite.Relational.Value.Examples
lake env leanchecker Silmaril.Prelude.{Image,Read,Blob,IEEE754,SQLite} \
  Silmaril.Proofs.Prelude.{Blob,IEEE754} Silmaril.Semantics.SQLite.Relational.Value
lake env python3 tests/sqlite/arithmetic.py
```

If the pinned multi-module checker crashes, use the
[separate-process replay procedure](blob-sets.md#checks) with the same
module prefixes.

The [audit](../../../Silmaril/Prelude/Image/Axioms.lean) checks imported API
declarations transitively against the three standard axioms in
[`policy.toml`](../../../policy.toml). Runtime guards supplement kernel proofs.
