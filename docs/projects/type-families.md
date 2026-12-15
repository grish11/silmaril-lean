# From type codes to layouts and selected images

[TypeFamily](../../Silmaril/Prelude/TypeFamily/Defs.lean) assigns each code
`i : ι` a sort `F.El i`. Write `F.code i` as a sort to keep the interpretation
attached to the code. Pure decoding can return propositions. Byte models use
carriers in `Type u`. Two families can interpret the same vocabulary in
different ways.

## Choose the information you need

| Import under `Silmaril.Prelude.TypeFamily` | Operations |
| --- | --- |
| [Defs](../../Silmaril/Prelude/TypeFamily/Defs.lean) | Decode codes, pull back along a function with `reindex`, or use `ordered xs` for a list |
| [Geometry](../../Silmaril/Prelude/TypeFamily/Geometry.lean) | `F.layouts`, `F.layoutsIn abi`, `F.geometry`, `union`, `unionOf` |
| [Thms](../../Silmaril/Prelude/TypeFamily/Thms.lean) | Union member, offset, capacity and agreement with C records |
| [Models](../../Silmaril/Prelude/TypeFamily/Models.lean) | `F.fixed`, `F.fixedIn abi`, `F.dynamic`, `F.lift`, `flatten` |
| [Bundles](../../Silmaril/Prelude/TypeFamily/Bundles.lean) | Model collections, profile selection, projections and initial objects |
| [Catalogue](../../Silmaril/Prelude/TypeFamily/Catalogue.lean) | Entries with executable selectors for scalar codes |

The geometry operations need only the corresponding layout classes at each
code. For a list such as `[.int, .long, .int]`, use
`unionOf (ABI.field target) codes`. For an indexed table on `Fin n`, use
`union fields`. The optional packing flag affects effective alignment.
Order and repetitions survive. All arms start at zero. The result is the
existing `CLayout.Layout`, including tail padding. An empty list gives size
zero and alignment one as a mathematical convention. The API makes no
claim that a C compiler accepts an empty declaration.

## Select one image

`Fixed` pairs a layout with a model indexed by that layout.
`Dynamic` pairs a value-dependent geometry with its model.
Use `Fixed.dynamic` to mix fixed and variable-width entries.
For any code type, `F.lift` builds a dynamic model on
`F.Value = Sigma F.El`. The index selects the payload's geometry, validity
relation and mask. It occupies no bytes. This operation neither
pads to a union's capacity nor writes a discriminator.

At fixed width, unmarked bytes can vary freely. A marked byte may still
be irrelevant. `Precise` guarantees that changing each marked in-range
byte can invalidate some image of that value. `NoPadding` additionally
requires all in-range bytes to be marked. `lift_precise_iff` and
`lift_noPadding_iff` show that each guarantee holds for the lifted model
exactly when it holds at every code. The reserved-slot example marks an
unused byte and proves that this sound mask is imprecise.

`flatten s x` denotes the abstract blob for `s.encode x`. The latter is the
executable byte array. `flatten_valid` and `flatten_size` prove membership
and width. `flattenOf`, `flattenIn` and `flattenDynamic` use the selector
for the corresponding concrete model. No operation extracts an executable
selector from existential nonemptiness or assumes images are unique.
`Entry` packages a carrier, model and selector at a specified layout.

```lean
module

import Silmaril.Prelude.TypeFamily.Catalogue

open Silmaril TypeFamily

private def fields := Entry.family rust
private def active : fields.code .bool := true

example : (rust .bool).model.valid active
    (flatten (Entry.liftSelector rust) ⟨.bool, active⟩).out :=
  flatten_valid (Entry.liftSelector rust) ⟨.bool, active⟩
```

## Keep defaults separate from explicit profiles

A `Bundle P` has one carrier and one fixed interpretation per profile.
Use `Default` for a single model, `Bundle A` for explicit ABIs,
`Chosen A` to select a default from those ABIs, or `Both A` for an
independent default. In `Both A`, `none` selects the default and
`some a` selects the explicit ABI. `Chosen.both` derives the default,
while `Bundle.withDefault` supplies it separately. The
[counter example](../../Silmaril/Prelude/TypeFamily/Examples.lean)
uses an alignment-one wire format and retains the native ABI alignments.

A `Bundle.Hom` maps values and preserves their layout, valid images in
both directions, and in-range mask. Restricting profiles along `Q → P`
and forgetting models preserve identities and composition. The projections
`Both.default` and `Both.abis` use those restrictions. Arrows between
chosen bundles preserve the resulting default and explicit observations.
They need not preserve the name of the default ABI.

`Bundle.initial P` uses an empty carrier and geometry of size zero and
alignment one. Preservation is quantified over source **values**. This
makes the empty function an arrow even to objects of different sizes.
`initial_unique` proves uniqueness. `Chosen.initial p` also needs a
profile value. If the vocabulary is empty, no chosen bundle exists.

## Storage and language validity

* `c` and `rust` select x86-64 System V. `cAt` and `rustAt` take an
  explicit [scalar target](../../Silmaril/Prelude/ScalarABI/Defs.lean).
  Carriers can vary with the target. C `long` uses eight bytes on SysV64
  and four on Win64. These entries use little-endian words. Integer codes
  retain their rank and signedness in the index. View the word with
  `toInt` or `toNat` as appropriate. Floating slots retain raw bits.
* `Entry.raw_covers` admits every byte array of the prescribed width.
  Rust and WIT booleans use the lowered images 0 and 1. Characters use
  Lean's Unicode scalar type. These choices specify emitted bytes only.
  C pointer slots use an address word without a provenance guarantee.
  `Entry.ofWord_noPadding` certifies the singleton emission policy for
  words. It says nothing about whether a word denotes a legal address.
* The optional [Wasm adapter](../../Silmaril/Wasm/Component/TypeFamily/Defs.lean)
  takes the existing `Wasm.AddrType` values `.i32` and `.i64` for
  memory32 and memory64. `wasmAt` uses natural numeric slots.
  `addressAt` selects a single address word. `witAt` covers the component
  primitive grammar. Its string entry and `descriptorAt` store the
  pointer and length words of an indirect header.
  `descriptor_list_layout` checks the dynamic-list geometry against the
  [canonical ABI](../../Silmaril/Wasm/Component/Reference/ABI/Layout/Defs.lean).
  Bounds, string encoding, ownership and validity of referenced elements
  require separate checks on the external memory.

## Verification

The [Prelude examples](../../Silmaril/Prelude/TypeFamily/Examples.lean)
and [Wasm examples](../../Silmaril/Wasm/Component/TypeFamily/Examples.lean)
include executable byte and placement checks. From the root project run

```sh
lake build --wfail +Silmaril.Wasm.Component.TypeFamily.Axioms
lake env leanchecker --fresh Silmaril.Wasm.Component.TypeFamily.Axioms
```
