# Named and tagged offset sets

Use `Silmaril.Prelude.OffsetSet.Named.Thms` for layouts and
`Silmaril.Prelude.OffsetSet.Named.Category.Thms` for conversions. Names
below are in `Silmaril.OffsetSet.Named`. The [compiled guide](../../Silmaril/Prelude/OffsetSet/Named/Examples.lean)
includes a checked layout with anonymous padding, two named zero-size
fields and a carrier with a fixed schema.

## Choosing labels

A `Row L` is a pair `(label, span)`. The complete row is the member of
the set. A duplicate row occurs once. Different labels at the same span
remain different rows. Fields whose identities depend on their position
can include an index in the label.

| Label type | Row notation | Selector for an optional name |
| --- | --- | --- |
| `ι` | `Row ι` | `some` |
| `Option ι` | `OptionalRow ι` | `id` |
| `ι × τ` | `TaggedRow ι τ` | `fun p => some p.1` |
| `Option ι × τ` | `OptionalTaggedRow ι τ` | `Prod.fst` |

With optional names, a tag can distinguish padding from an anonymous
payload. A sum type for the label can also give padding its own variant.
`UniqueNames selector A` is an independent constraint. Two rows with
the same present name must agree as whole rows, including their tags.
It places no restriction on absent names.

## Representation and construction

The [classes](../../Silmaril/Prelude/OffsetSet/Named/Defs.lean) select a
label type for a carrier. Each supplies the corresponding
[unlabelled offset API](offset-sets.md). Use distinct wrappers for
independent interpretations of the same data.

| Class | Projection | Unlabelled class |
| --- | --- | --- |
| `HasRows L H` | `rows x : Set (Row L)` | `HasOffsets H` |
| `HasFiniteRows L H` | `toFinite x : Finite L` | `HasFiniteOffsets H` |
| `HasDisjointRows L H` | `toNamedDisjoint x : Disjoint L` | `HasDisjointOffsets H` |

Use the class's `.ofFn` with a projection to the corresponding value.
To enrich an existing core interpretation, use `.withOffsets` and
prove that erasing the proposed rows gives exactly `offsets x`. For
finite and disjoint rows this constructor reuses the supplied
`HasFiniteOffsets` instance. `erase_rows`, `mem_offsets`,
`sorted_toFinite` and `toDisjoint_toNamedDisjoint` give the
[agreement laws](../../Silmaril/Prelude/OffsetSet/Named/Thms.lean).

- `Finite.ofList xs` identifies lists by equality of their row
  membership sets. Mapping to spans followed by the core's strict
  lexicographic normalization respects that equality. Consequently
  `toSorted` computes without an order or equality test on labels.
- `Disjoint.ofList xs h` accepts `h : Owns (listRows xs)`.
  `Disjoint.ofCheck xs h` accepts `h : checkDisjoint xs = true`.
  The executable check compares every pair of positions. It allows
  zero-size fields anywhere and accepts disjoint fields in any order.
  It rejects repeated positive rows even when they are identical.
  Use the proof constructor for such inputs.
- Sets, lists and finsets of rows have instances. The
  [finset conversion](../../Silmaril/Prelude/OffsetSet/Named/Finset/Thms.lean)
  `Finite.ofFinset` needs no label comparison. With `DecidableEq L`,
  `Finite.finsetEquiv` and `Disjoint.finsetEquiv` give executable
  equivalences with a finset of whole rows and a finset with an ownership
  proof, respectively.

## Ownership and information loss

`Owns A` says that two rows containing the same byte are equal.
`owner` gives the unique row for any byte known to be covered.
`owns_iff` characterizes ownership by two conditions.

1. The erased span set is pairwise disjoint.
2. Every positive span has at most one label (`UniquePositiveLabels`).

Without the second condition, two distinct rows can erase to one
positive span. Zero-size fields own no bytes and can share an offset
or even a span. `injOn_span_iff` gives the stronger condition for
span projection to be injective on all rows of a layout. None of these
laws recovers forgotten labels from an arbitrary unlabelled layout.

## Transformations and categories

[Row maps](../../Silmaril/Prelude/OffsetSet/Named/Map/Thms.lean)
`Finite.map` and `Disjoint.map` can change spans and labels.
`Disjoint.map` requires ownership of the resulting set.
`Finite.members_map` describes exact set image, and
`Finite.map_injective` requires an injective row function.
`relabel` leaves spans unchanged, so it preserves ownership even
when labels merge.

[SetObj, FiniteObj and DisjointObj](../../Silmaril/Prelude/OffsetSet/Named/Category/Defs.lean)
take the label type as a parameter and reuse `Image.SpecificObj`.
The categories use carriers and labels in `Type`. The layout core
permits higher universes. Use `.of H` to bundle the selected instance.
`.homMk` and `.preserves` express equality of the complete labelled
sets at each point.

`.normalize X` is the unique arrow to `.normal L` by `.terminal L`.
`.opNormalize X` is the corresponding arrow out of the initial
object in the opposite category by `.opInitial L`. Both use the
carrier-to-layout function. A carrier may realize only one layout.

The [functor laws](../../Silmaril/Prelude/OffsetSet/Named/Category/Thms.lean)
distinguish forgetting a refinement from forgetting information.

- `.toFinite` and `.toSet` retain all labelled rows and are fully
  faithful. `.forgetLabels` lands in the corresponding
  [unlabelled category](offset-categories.md). `.forgetLabels_of`,
  `.forgetLabels_toFinite` and `.forgetLabels_toSet` give the
  agreement and commuting laws.
- `.relabel f` acts by the image of each row set. `.relabel_comp`
  gives equality of the composite functors. `.relabelIdIso` uses
  identity functions to identify the rebuilt evaluator graph with the
  original selected interpretation. Relabelling commutes with both
  refinement functors and erasure.
- For disjoint layouts, `.forgetTags` and `.forgetNames` retain
  the first and second label components respectively. `.optionalNames`
  and `.optionalTagged` wrap each present name in `some`.
  `.optional_forgetTags` and `.optional_forgetNames` show the two
  ways of forgetting agree. Removing optionality requires a policy for
  missing names or a proof that all names are present.

## Checks

```sh
make check CHECK_TARGETS='+Silmaril.Prelude.OffsetSet.Named.Examples +Silmaril.Prelude.OffsetSet.Named.Axioms'
lake env leanchecker --fresh Silmaril.Prelude.OffsetSet.Named.Examples
```

The [audit](../../Silmaril/Prelude/OffsetSet/Named/Axioms.lean) checks
transitive axioms in the labelled API, its examples and its proofs.
