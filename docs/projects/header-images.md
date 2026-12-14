# Whole-header images and categories

All names below are in `Silmaril.Header` unless qualified. The
[core definitions](../../Silmaril/Prelude/Header/Defs.lean) and
[image laws](../../Silmaril/Prelude/Header/Thms.lean) use the Prelude without
Mathlib. Import `Silmaril.Prelude.Header.Category.Thms` for the category API.

## Certifying an interpretation

Choose a raw type `R` with `Silmaril.Blob.Image R`, `Blob.Canon R` and
`Faithful R`. The evaluator certifies one blob per raw value.
`Faithful.injective` requires that the encoding distinguish raw values.
A decoder left inverse is one way to prove injectivity. There is no assumption
that every byte string decodes.

For a carrier `H`, supply `Silmaril.Image R H` and `Blob.Image H`.
`Images R H` certifies their exact relational composition through the raw
encoding. For every point `h`, `Images.commutes` says

```lean
Blob.IsImage h b ↔ ∃ r : R, IsImage h r ∧ Blob.IsImage r b
```

`Images.blob_iff` replaces the last conjunct by `b = Blob.toBlob r`.
`Images.mem_iff` recovers raw membership from encoded membership.
`Images.inclusion_iff` and `Images.imageEq_iff` also compare different carriers.

| Pointwise property in the raw and blob interpretations | Equivalence |
| --- | --- |
| Some image exists | `Images.hasImage_iff` |
| No image exists | `Images.noImage_iff` |
| At most one image exists, including the empty case | `Images.isAtom_iff` |
| Exactly one image exists | `Images.isCanon_iff` |
| The singleton is a particular raw value or its encoding | `Images.canonImage_iff` |

`Specific R H` extends `Images R H` with `Silmaril.Canon R H` as a parameter.
All these laws refer to the supplied instances. They install no replacement
image or evaluator on the carrier. `project R h` is `Silmaril.canon R h`.
`field R get h` applies any raw accessor, including a dependent one.

- `Specific.image_iff` characterizes membership by equality to the projection.
  `Specific.image` supplies the member and its uniqueness via `.mem` and `.only`.
- `Specific.blobImage` certifies the encoded singleton.
  `Specific.blobCanon` is an explicit evaluator for carriers without a blob evaluator.
- With an existing `Blob.Canon H`, `Specific.ofBlobEq` constructs the certificate
  from equality of the two encodings. `Specific.toBlob_eq` gives the converse.
  An existing `Blob.Bytes` provider already supplies `Blob.Canon`.

A file can contain a header followed by unrelated bytes. Use a separate relation
such as `Blob.ReadBoth (Blob.segment ⟨0, size⟩) file header`. The
[consumer examples](../../Silmaril/Prelude/Header/Examples.lean) prove this read
and the failure of whole-blob equality for the same pair.

## Objects, arrows and universal properties

The core permits independent universes for raw values and carriers. The
[categories](../../Silmaril/Prelude/Header/Category/Defs.lean) use a common
arbitrary universe so the raw type and its subtypes are themselves carriers.
`P : R → Prop` defaults to the constantly true predicate. Every represented
raw value must satisfy `P`. An empty image satisfies this condition vacuously.

`SpecificObj.of R H P ok` and `ImagesObj.of R mode H P ok` bundle existing
instances. `SpecificObj.ofFn` and `ImagesObj.ofRel` construct fresh
interpretations local to one object. A full-subcategory object has
`X.obj.carrier` and `X.property`. An arrow has `f.hom.fn` and
`f.hom.respects`. Identity and composition use ordinary function identity and
composition. Write `A` for the source image at `x` and `B` for the target
image at `f.hom.fn x`.

| Category | Arrow condition | Terminal object and certificate |
| --- | --- | --- |
| `SpecificObj R` | Equal projections | `SpecificObj.raw`, `rawTerminal` |
| `SpecificObj R P` | Equal projections | `SpecificObj.restricted` on `{r // P r}`, `restrictedTerminal` |
| `ImagesObj R .preserve P` | A ⊆ B | One point with image P, `ImagesObj.fullTerminal` |
| `ImagesObj R .reflect P` | B ⊆ A | One point with empty image, `ImagesObj.emptyTerminal` |
| `ImagesObj R .exact P` | A = B | All subsets of P, `ImagesObj.subsetsTerminal` |

The [universal maps](../../Silmaril/Prelude/Header/Category/Thms.lean)
`SpecificObj.toRaw` and `toRestricted` read the projection.
`isoRestricted` and `terminalOfEquiv` transport the result to a named
validated type via a projection-preserving equivalence with the subtype.
A carrier with extra metadata can still be specific without being terminal.

Reflection keeps the function pointing forward. `ImagesObj.not_initial_of_point`
uses the empty carrier to rule out initiality of any inhabited carrier.
`raw_not_preserving_terminal` uses two distinct raw values and
`raw_not_reflecting_terminal` uses the empty image. In the actual opposite
specific categories, `SpecificObj.rawOpInitial` and `restrictedOpInitial`
follow from Mathlib's `IsTerminal.op`.

## Forgetting and restricting

[Comparison functors](../../Silmaril/Prelude/Header/Category/Comparison/Thms.lean)
leave the functions unchanged. `Mode.blob_iff` and `ImagesBundle.Hom.blobs`
give the byte interpretation of the arrow condition.
`SpecificObj.toImages` is fully faithful in every mode by
`fullyFaithfulToImages`. `ImagesObj.weaken` goes from exact to any mode.
`toImages_forget`, `weaken_forget`, `toImages_weaken`, `toImages_inclusion`
and `weaken_inclusion` are equalities of functors.

Both object namespaces provide the same
[predicate operations](../../Silmaril/Prelude/Header/Category/Restriction/Thms.lean).
For `ImagesObj`, pass the mode after `R` in the isomorphism constructors.

- `inclusion h` uses a pointwise implication from P to Q.
  `inclusion_id`, `inclusion_comp` and `inclusion_forget` hold definitionally.
  `SpecificObj.restrictedMap_comp` and `toRestricted_inclusion` give the
  corresponding equations for maps between predicate subtypes.
- `intersectionIso R P Q` identifies the category on P ∧ Q with the Mathlib
  full subcategory of P satisfying Q. `intersectionEquivalence` gives the
  induced equivalence. The strict inverse laws are `.hom_inv_id` and
  `.inv_hom_id` in `CategoryTheory.Cat`. Both functor composites reduce to
  identities.
- `restrictionIso R P Q S h` allows a named S with
  `h : ∀ r, S r ↔ P r ∧ Q r`. `restrictionIso_inclusion` identifies
  the composite through the full subcategory with direct inclusion.

For example, take P to be validity and Q to be either width predicate. For
a narrower ABI implying one width, take P to be that width conjoined with
validity, Q to be the ABI, and S to be the ABI conjoined with validity.
The examples check this construction and its forgetful diagram. The format
supplies the predicates and the ABI-to-width implication.

## Verification

Use the repository's [Lean pin](../../lean-toolchain) and
[dependency pins](../../lake-manifest.json).

```sh
lake build --wfail +Silmaril.Prelude.Header.Examples +Silmaril.Prelude.Header.Axioms
lake env leanchecker --fresh Silmaril.Prelude.Header.Examples
```

The [audit](../../Silmaril/Prelude/Header/Axioms.lean) checks the transitive
axioms of declarations owned by the header topic against `propext`,
`Classical.choice` and `Quot.sound`.
