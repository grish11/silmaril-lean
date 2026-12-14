# Categories of offset-set carriers

Import `Silmaril.Prelude.OffsetSet.Category.Thms` and use the
`Silmaril.OffsetSet` namespace. For finite maps, import
`Silmaril.Prelude.OffsetSet.Category.Map.Thms` as well.

## Objects and conversions

An offset set records complete `Span` values (start and length).
`Span.pairEquiv` identifies a span with a pair of natural numbers.
Two layouts can cover the same bytes and disagree on their fields or
zero-width markers.

Each [category](../../Silmaril/Prelude/OffsetSet/Category/Defs.lean) is a
specialization of [`Image.SpecificObj`](header-images.md). An object
bundles a carrier in `Type` and a projection to a normal form. Use
`.of H` for any carrier with the corresponding
[core instance](../../Silmaril/Prelude/OffsetSet/Defs.lean).

| Category | Instance for `.of H` | Normal form | Conversion on a point |
| --- | --- | --- | --- |
| `SetObj` | `HasOffsets H` | `Set Span` | `offsets x` |
| `FiniteObj` | `HasFiniteOffsets H` | `Sorted` | `toSorted x` |
| `DisjointObj` | `HasDisjointOffsets H` | `SortedDisjoint` | `toDisjoint x` |

In each namespace, `pairs X x` gives the exact set represented by
`x : X.obj.carrier`. An arrow `f : X ⟶ Y` has a forward function
`f.hom.fn`. Use `preserves f x` to obtain

```lean
pairs Y (f.hom.fn x) = pairs X x
```

Conversely, `homMk fn h` constructs an arrow from a function and this
pointwise equality. Strict lexicographic order by start and then length
makes a sorted list unique for its set of pairs. The finite projection
retains that list for computation. The disjoint projection additionally
carries a proof that distinct fields share no byte.

## Direction of the universal property

The [universal maps](../../Silmaril/Prelude/OffsetSet/Category/Thms.lean)
have the same names in all three namespaces.

- `normalize X : X ⟶ normal` reads the projection. `terminal` certifies
  terminality in the forward category. `normalize_unique` says every
  arrow to the normal form is this conversion.
- `ReverseSetObj`, `ReverseFiniteObj` and `ReverseDisjointObj` are
  the actual opposite categories. `opNormalize X : op normal ⟶ op X`
  uses the same conversion. `opInitial` certifies initiality there.
  Unwrapping the opposite arrow still yields a function from the carrier
  to the normal form.
- No carrier has to realize every layout. `normal_not_initial` uses
  `Image.SpecificObj.not_initial_of_point`. The normal form contains an
  empty layout, and there can be no function from an inhabited type to
  the empty carrier. The examples also rule out conversion of all finite
  layouts to a carrier representing just one layout.

## Forgetting structure

The [projection functor](../../Silmaril/Prelude/Image/Category/Projection/Thms.lean)
`Image.SpecificObj.mapValue` changes the value while retaining the
carrier and function. The offset functors `DisjointObj.toFinite`,
`FiniteObj.toSet` and `DisjointObj.toSet` are fully faithful. Their
certificates are `fullyFaithfulToFinite` and `fullyFaithfulToSet` in
the source namespace.

- `DisjointObj.toFinite_toSet` equates the two paths to `SetObj`.
  `toFinite_forget` and `toSet_forget` commute with `.forget` to types.
- `normalize_toFinite` and `normalize_toSet` commute with conversion
  of the normal forms. These diagrams hold definitionally.
- `toFinite_of`, `toSet_of` and `pairs_of` connect the functors and
  projections to the inherited core instances.

For a format with a certified layout function `layout : H → SortedDisjoint`,
register `HasDisjointOffsets.ofFn layout` and use `DisjointObj.of H`.
The encoded data, validation and layout computation remain the format's
responsibility. There is no requirement to reconstruct `H` from a layout.

## Alternative presentations

- Use `SetObj.of (Set (Nat × Nat))` or the set normal form.
- `FiniteObj.lists` and `FiniteObj.finsets` interpret spans.
  `FiniteObj.of` also accepts lists and finsets of pairs.
  `toLists_normalize` proves that exporting the canonical order and
  normalizing returns the same sorted layout. A list may lose duplicates
  or change order in the other direction.
- `FiniteObj.finsetIso` converts between finsets and sorted layouts in
  both directions.
- The [map objects](../../Silmaril/Prelude/OffsetSet/Category/Map/Thms.lean)
  are `FiniteObj.partialMaps` and `FiniteObj.finsupps`.
  `partialMapIso` identifies partial maps with the `Functional` layouts
  (one size per present start). `finsuppIso` identifies natural-valued
  finitely supported functions with `PositiveFunctional` layouts, where
  zero means absence. The inverse conversions use the core graph
  equivalences. Disjointness is a separate property.

## Verification

The [examples](../../Silmaril/Prelude/OffsetSet/Category/Examples.lean)
exercise executable normalization, the inverse map conversions
and opposite arrows. `cannot_drop_marker` rules out an exact conversion
between two layouts with equal coverage. `no_total_finsupp_conversion`
uses that marker to rule out a map from all finite layouts to Finsupp.

Use the [toolchain](../../lean-toolchain) and [dependency pins](../../lake-manifest.json).

```sh
make check CHECK_TARGETS='+Silmaril.Prelude.OffsetSet.Category.Examples +Silmaril.Prelude.OffsetSet.Category.Axioms'
lake env leanchecker --fresh Silmaril.Prelude.OffsetSet.Category.Examples
```

The [audit](../../Silmaril/Prelude/OffsetSet/Category/Axioms.lean) checks
transitive axioms in the offset categories and the projection functor
against the repository's standard ceiling.
