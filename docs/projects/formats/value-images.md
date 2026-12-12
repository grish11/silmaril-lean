# Value images and reads

A disk sector, a buffer and a byte array can denote the same bytes. A cell can
also denote a SQL integer while having a byte encoding. Choose the value type
explicitly to specify which observation matters.

The APIs live in `Silmaril`. Import a topic's `Defs` for the data and
instances, or its `Thms` for the laws as well. The [library root](../../../Silmaril.lean)
re-exports these headers. The narrow imports require only Lean's `Init` and
other prelude modules.

## Images

[`Silmaril.Prelude.Image.Thms`](../../../Silmaril/Prelude/Image/Thms.lean)
uses `Image V S` with independent universes for values and states.
Its field `IsImage s v` is membership in a curried relation `S → V → Prop`.
This corresponds to `(s, v) ∈ R` for the scoped
[`S -|> V` notation](../../../Silmaril/Semantics/Accept/Rel/Defs.lean).
The prelude needs neither the higher region nor its notation.

| Proposition class | Condition |
| --- | --- |
| `HasImage V s` | Some value belongs |
| `IsAtom V s` | At most one belongs, including the empty case |
| `IsCanon V s` | Exactly one belongs |
| `CanonImage s v` | The image is the singleton containing `v` |

`Canon V S` takes the selected `Image V S` as a parameter and proves
`IsImage s v ↔ v = canon V s`. Register `Image.ofFn f` and `Canon.ofFn f`
for a computed interpretation. A singleton proof by itself requires no
evaluator. There is no instance that runs classical choice to supply one.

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
specializes these APIs to `Blob := Erased ByteArray`.
`Blob.ofBytes` preserves exact byte equality by `Erased.mk_inj`.
The erased value carries no byte payload at runtime. Only proofs use
`Erased.out`. To expose executable bytes, register `Blob.imageOfBytes f`
and `Blob.Bytes.ofFn f`, or certify an existing relation with `Blob.Bytes`.
The certificate is erased and `Blob.bytes` calls the provider.

`Blob.segment? span bytes` checks `span.start + span.length ≤ bytes.size`
before extracting that half-open interval. An empty span at the end succeeds.
Any overrun returns `none`. `Blob.readBoth_segment_iff` connects this check
to the abstract range `Blob.segment span`. See the
[sector and list-backed buffer](../../../Silmaril/Prelude/Blob/Examples.lean).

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

All five built-in pairs supply the law. To lift a custom non-null carrier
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

`SQLite.Real` shares the [relational model's](../../../Silmaril/Semantics/SQLite/Relational/Value/Defs.lean)
binary64 bits and NaN exclusion proof. Storage equality distinguishes signed
zeros and admits both infinities. `Real.ofBits` and `ofFloat?` reject NaNs.
`add?`, `sub?`, `mul?` and `div?` use Lean's
[IEEE 754 operations](https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/Init/Data/Float/Float.lean)
and return `none` for a NaN result. These total functions describe binary64
arithmetic. SQL comparison, division by zero rules, collations, arbitrary
encoded text and C API metadata are outside this prelude model.

## Checks

From the repository root with the [pinned toolchain](../../../lean-toolchain),
run the following in Bash.

```sh
lake --wfail build +Silmaril.Prelude.{Image,Read,Blob,SQLite}.Examples \
  +Silmaril.Prelude.Image.Axioms +Silmaril.Semantics.SQLite.Relational.Value.Examples
lake env leanchecker Silmaril.Prelude.{Image,Read,Blob,SQLite} Silmaril.Semantics.SQLite.Relational.Value
```

The [audit](../../../Silmaril/Prelude/Image/Axioms.lean) checks imported API
declarations transitively against the three standard axioms in
[`policy.toml`](../../../policy.toml). Runtime guards supplement kernel proofs.
