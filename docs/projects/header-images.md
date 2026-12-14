# Image categories, relational composition and header views

Import `Silmaril.Prelude.Image.Category.Thms` for the category API.
The names in the first three sections are in `Silmaril.Image`. The value
type can be arbitrary. No encoding, decoder or byte interpretation is
required. A specific object computes one value per carrier point.

## Optional composition

The [composition core](../../Silmaril/Prelude/Image/Composition/Defs.lean)
uses only the image API and permits independent universes.
`comp W R H` constructs an `Image W H` from `Image R H` and `Image W R`.
For a carrier with an existing `Image W H`, use `Composes W R H` to certify

```lean
IsImage h w ↔ ∃ r : R, IsImage h r ∧ IsImage r w
```

Both legs can be empty or multivalued. The [composition laws](../../Silmaril/Prelude/Image/Composition/Thms.lean)
make the distinction explicit.

- `Composes.hasImage_iff` requires at least one possible intermediate value
  that itself has an image.
- `Composes.ofCanonImage` identifies the composite image set at a singleton
  point with the entire image set of its unique intermediate value.
- `Composes.ofCanon` certifies the square from these set equalities given
  an evaluator for the intermediate values.

[Postcomposition](../../Silmaril/Prelude/Image/Category/Composition/Thms.lean)
is a functor `ImagesObj.postcompose W m` in every mode. It retains the
carrier and functions and interprets values through `Image W R`. Its target
has no predicate restriction. `postcompose_of` identifies the new relation
with an existing certified interpretation. `postcompose_forget`,
`inclusion_postcompose` and `weaken_postcompose` are definitional equalities.

The [JSON consumer](../../Silmaril/Formats/JsonWire/Image/Examples.lean)
first forms a category of tagged syntax trees with no byte instances in
scope. It then interprets a tree by **all** texts accepted for that tree by
the repository's [RFC 8259 reader](../../Silmaril/Formats/JsonWire/Defs.lean).
`singleton_tree_many_spellings` proves that `null` with and without surrounding spaces gives
distinct blobs at a single canonical tree. The `spellings` functor uses
`toImages .exact` followed by `postcompose Blob .exact`. The printer plays
no role.

## Objects, arrows and universal properties

The [categories](../../Silmaril/Prelude/Image/Category/Defs.lean) use a common
arbitrary universe so the raw type and its subtypes are themselves carriers.
`P : R → Prop` defaults to the constantly true predicate. Every represented
raw value must satisfy `P`. An empty image satisfies this condition vacuously.

`SpecificObj.of R H P ok` and `ImagesObj.of R mode H P ok` bundle existing
instances of `Image R H`, with `Canon R H` for specific objects.
`SpecificObj.ofFn` and `ImagesObj.ofRel` construct fresh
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

The [universal maps](../../Silmaril/Prelude/Image/Category/Thms.lean)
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

[Comparison functors](../../Silmaril/Prelude/Image/Category/Comparison/Thms.lean)
leave the functions unchanged.
`SpecificObj.toImages` is fully faithful in every mode by
`fullyFaithfulToImages`. `ImagesObj.weaken` goes from exact to any mode.
`toImages_forget`, `weaken_forget`, `toImages_weaken`, `toImages_inclusion`
and `weaken_inclusion` are equalities of functors.

Both object namespaces provide the same
[predicate operations](../../Silmaril/Prelude/Image/Category/Restriction/Thms.lean).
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

## Header views

The names in this section are in `Silmaril.Header`. The
[header definitions](../../Silmaril/Prelude/Header/Defs.lean) and
[image laws](../../Silmaril/Prelude/Header/Thms.lean) use no Mathlib.

For a raw type `R` and carrier `H`, supply `Blob.Image R`,
`Silmaril.Image R H` and `Blob.Image H`.
`Images R H` abbreviates `Image.Composes Blob R H` and certifies exact
composition through the raw interpretation. For every point `h`, `Images.commutes` says

```lean
Blob.IsImage h b ↔ ∃ r : R, IsImage h r ∧ Blob.IsImage r b
```

If a `Blob.Canon R` evaluator certifies one blob per raw value,
`Images.blob_iff` replaces the last conjunct by `b = Blob.toBlob r`.
The existence and absence laws below then follow. `Images.blobAtom` also
shows that a point with at most one raw image has at most one blob image.

With `Faithful R`, the encoding distinguishes raw values by
`Faithful.injective`. A decoder left inverse suffices. There is no
assumption that every byte string decodes. Under this additional hypothesis,
`Images.mem_iff` recovers raw membership from encoded membership.
`Images.inclusion_iff` and `Images.imageEq_iff` also compare different carriers.
`Header.Mode.blob_iff` characterizes all three arrow conditions on bytes.
Injectivity gives the reverse uniqueness implications below.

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
- `Specific.blobImageEq` identifies the carrier's byte image set with that
  of the projection, without any singleton assumption on bytes.
- Given `Blob.Canon R`, `Specific.blobImage` certifies the encoded singleton.
  `Specific.blobCanon` is an explicit evaluator for carriers without a blob evaluator.
- With both `Blob.Canon R` and `Blob.Canon H`, `Specific.ofBlobEq` constructs the certificate
  from equality of the two encodings. `Specific.toBlob_eq` gives the converse.
  An existing `Blob.Bytes` provider already supplies `Blob.Canon`.

A file can contain a header followed by unrelated bytes. Use a separate relation
such as `Blob.ReadBoth (Blob.segment ⟨0, size⟩) file header`. The
[consumer examples](../../Silmaril/Prelude/Header/Examples.lean) prove this read
and the failure of whole-blob equality for the same pair.

The [header category interface](../../Silmaril/Prelude/Header/Category/Defs.lean)
re-exports the ordinary categories. Its `.of` constructors check the
header square. Only the selected raw relation and, for a specific object,
its evaluator are stored. To view bytes, use
`Image.ImagesObj.postcompose Blob m`, preceded by `toImages m` for specific
objects. Equality with the independently selected byte interpretation follows
from the square. The header interfaces for predicates and terminal objects
use the same implementation as all other image categories.

## Verification

Use the repository's [Lean pin](../../lean-toolchain) and
[dependency pins](../../lake-manifest.json).

```sh
lake build --wfail +Silmaril.Prelude.Header.Examples +Silmaril.Prelude.Header.Axioms
lake build --wfail +Silmaril.Formats.JsonWire.Image.Examples
lake env leanchecker --fresh Silmaril.Formats.JsonWire.Image.Examples
lake env leanchecker --fresh Silmaril.Prelude.Header.Examples
```

The [audit](../../Silmaril/Prelude/Header/Axioms.lean) checks the transitive
axioms of declarations owned by the composition, category and header topics against `propext`,
`Classical.choice` and `Quot.sound`.
