# Value reflection by family and tag

[ValueFamily.Defs](../../Silmaril/Prelude/ValueFamily/Defs.lean) describes
operations on Lean values. It depends only on the general
[TypeFamily](../../Silmaril/Prelude/TypeFamily/Defs.lean) API. The family key
`F` selects the vocabulary `Tag F` and the payload type `El F t` at each tag.
`family F` exposes the same interpretation as a `TypeFamily`. Different keys
can share tags and interpret them differently. Different carriers can use
the same family. Key, tag, payload and carrier universes are independent.

## Different carriers for the same fields

```lean
module
import Silmaril.Prelude.ValueFamily.Thms
open Silmaril.ValueFamily

inductive CounterField
instance : Family CounterField := ⟨Unit, fun _ => Nat⟩

instance : Intersection Nat CounterField := ⟨fun _ n => n⟩
instance : Product Nat CounterField := ⟨fun f => f (), fun _ _ => rfl, fun _ => rfl⟩

instance : Intersection (List Nat) CounterField := ⟨fun _ xs => xs.length⟩

example : projectField CounterField () [2, 3, 5] = (3 : Nat) := rfl
example : PartialProduct Nat CounterField := inferInstance
```

The list view forgets the elements. A length cannot reconstruct the original
list. The natural-number view supports both directions.

| Operation | Required evidence |
| --- | --- |
| `projectField F t x`, `injectVariant F t a` | A single `ProjectField T F t` or `InjectVariant T F t` |
| `project F t x`, `fields F x` | `Intersection T F` projects any tag, possibly with repetition or information loss |
| `PartialProduct.assemble?` | Success gives exactly the supplied fields. Every value's fields reassemble to that value |
| `Product.assemble` | Every complete tuple is admissible, with both inverse laws |
| `inject F t a`, `pack F s` | `Union T F` supplies all constructors, allowing overlap |
| `KnownArm.recover?` | Recovers payloads at the injected tag. Other inputs are unconstrained |
| `getTag F x`, `unpack F x` | `GetTag` reports a tag. `Variant` additionally reads a payload of the reported type |

`ProjectFieldTo T F t U` and `InjectVariantFrom T F t U` allow a separate
representation `U` at one tag. Such operations need no family-wide provider.
A family-wide instance supplies the canonical per-tag operation at low
priority. To combine individual providers explicitly, use
`Intersection.ofFields` or `Union.ofVariants`. The family laws apply to the
chosen family-wide operations. Independently supplied overrides require
their own compatibility proofs.

## Find a tag or recover an arm

[Thms](../../Silmaril/Prelude/ValueFamily/Thms.lean) separates the following
guarantees.

- `KnownArm.injective` gives injectivity within one arm. Two arms can still
  store identical values. Recovery can return `none` for an empty arm.
- `CheckTag` can test one tag. Given decidable tag equality, its default
  compares against `getTag`. This only tests what the provider reports.
- `LawfulTag` proves that every injection reports its own tag. Its
  `disjoint` theorem rules out overlap between distinct tags.
- `LawfulVariant` recovers the entire tagged payload after injection.
  It supplies `LawfulTag` and, with decidable tag equality, `KnownArm`.
- `Coproduct` also reconstructs every carrier value. It supplies
  `LawfulVariant`. A tag read from storage still needs evidence relating it
  to the semantic value.

## Names, order and transport

[Metadata](../../Silmaril/Prelude/ValueFamily/Metadata.lean) keeps optional
`Labels` and possibly sparse `Positions` independent. `Ordered` supplies
a count, inverse maps to and from `Fin count`, and default positions.
`Positions.InOrder` checks a separate position table against that order.
Use `Labels.absent` or `Positions.absent` explicitly for an unused table.

Combine `Named`, `Indexed`, `AtLeastOne` and `ExactlyOne` as needed.
For example, `Ordered` with `Labels` permits missing labels. Add `Named`
to require one at every tag. Display labels may repeat. `UniqueLabels`
requires uniqueness of the present labels. A `NameRef` identifies one
unambiguous name and proves agreement with its ordinal when ordered.
`Struct T F` requires a projection and at least one unique address per
field. Dense declaration positions suffice even with duplicate labels.

Weak `Intersection.reindex` and `Union.reindex` accept arbitrary tag maps
and one-way payload conversions. For reversible changes, use
[Transport](../../Silmaril/Prelude/ValueFamily/Transport.lean).
`Reindex F G` combines a tag equivalence with a payload equivalence at each
tag. It induces `tuples` and `payloads` equivalences. Compose these with
`Product.equiv` or `Coproduct.equiv`, then use the explicit `ofEquiv`
constructors. Metadata and storage agreement require separate evidence.

## Connect to C storage

[Slots](../../Silmaril/Prelude/ValueFamily/Slots.lean) links a finite family
to existing [C reflection](c-reflection.md). `SlotMap F s` checks the count,
payload types in declaration order, and every present label. `index` and
`tag` are inverse. `atTag` and `atSlot` transport the supplied dictionaries
using type equality. This bridge uses the small universes of `CReflect.Slots`.

In [Layout](../../Silmaril/Prelude/ValueFamily/Layout.lean), pass either
`CReflect.bindingOf T` or `CReflect.bindingIn abi T` as the binding `b`.
With the appropriate slot maps, `SlotMap.variant? F b t` locates a stored
arm and `SlotMap.field F b v t` locates a field within variant `v`.
`provider_matches` uses the binding's typed agreement proof to certify the
transported child provider. A tag-only enum has no stored arm. Placement
never identifies an active value, assigns enum integer codes, or chooses a
byte or pointer policy.

See the [consumer tests](../../Silmaril/Prelude/ValueFamily/Examples.lean)
for an invalid tuple, overlapping constructors, sparse tags, a permutation
with heterogeneous payloads, and a packed member under an arbitrary ABI.

```sh
lake build --wfail +Silmaril.Prelude.ValueFamily.Axioms
lake env leanchecker --fresh Silmaril.Prelude.ValueFamily.Axioms
```
