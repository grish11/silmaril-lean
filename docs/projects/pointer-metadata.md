# Find pointer fields in declared storage

Use `pointerInfo T` to classify a type, or `PointerMeta.eitherPaths T`
to find the fields that can contain pointers. These queries concern
declared storage. They do not inspect values or follow pointees.

| Classification | Meaning |
| --- | --- |
| `.direct` | The slot itself is a pointer, including a pointer to another pointer |
| `.indirect` | A by-value subobject can hold a pointer |
| `.free` | The selected metadata rules out pointer slots |
| `.unknown` | The metadata does not settle the question |

A union can contain a pointer if **any** arm can. This makes no claim
about which arm is active. A known pointer dominates unknown siblings.
`Info.hasPointer` tests for a positive occurrence. A false result alone
does not establish freedom.

## Supply child evidence

[Shape](../../Silmaril/Prelude/PointerMeta/Shape.lean) combines
[CReflect slots](../../Silmaril/Prelude/CReflect/Defs.lean) with
[known storage types](../../Silmaril/Prelude/PointerMeta/Storage.lean)
and [pointer declarations](../../Silmaril/Prelude/PointerMeta/Pointer.lean).
A generated table should take a `Child` parameter per field type so
local evidence remains available when the aggregate instance is selected.

```lean
module

import Silmaril.Prelude.PointerMeta.Paths

open Silmaril CReflect PointerMeta

private structure Box (T : Type) where
  value : T

private instance (T : Type) : StructLike (Box T) := ⟨.single "value" T⟩

private instance (T : Type) [c : Child T] : Children (Box T) :=
  ⟨fun _ _ => c.evidence, .payloads⟩

example : PointerFree (Box (Box UInt32)) := inferInstance

example : (directPaths (Box (TypedPtr UInt32))).map
    (Path.ordinal (Box (TypedPtr UInt32))) = [(0, 0)] := by decide +kernel
```

`Child T` uses `HasPointerInfo T` if available. Only the child lookup
has a fallback to `.unknown`. An unannotated top-level type has no
default classification. `Overrides T` may refine an unknown child and
must preserve a known classification. `known_eq` proves the latter
for the selected dictionaries. An annotation is a declaration by its
provider. A nominal pointer field should use a pointer type. The refinement law rejects
overrides of a known integer slot.

The [PointerDecl](../../Silmaril/Prelude/Pointer/Defs.lean) bridge accepts
symbolic declarations as well as typed and untyped runtime pointers.
Target and nullability remain optional annotations on the declaration.
A raw address word alone is not a pointer declaration. Raw fixed-width
byte fields require the optional [Bytes](../../Silmaril/Prelude/PointerMeta/Bytes.lean)
import. Their contents may encode arbitrary addresses.

## Source fields and stored paths

The `Children.policy` determines what storage contributes to the root.

| Policy | Stored parts |
| --- | --- |
| `.payloads` | Record members or the alternatives of a bare union |
| `.tagged tag` | An enclosing tag and the union payload |
| `.tagOnly tag` | Only the tag. Source payloads are erased |

Within a variant, `direct T v`, `indirect T v`, `either T v` and
`unknown T v` list source fields in the declaration's own index type.
`fields T v` exposes the corresponding finite indices. `variants T`
summarizes each arm's fields. The *stored* lists `directPaths`,
`indirectPaths`, `eitherPaths` and `unknownPaths` retain both indices
and skip erased fields. An enclosing tag has no payload position.
Check `policy.tagInfo` separately.

For example, the [Choice test](../../Silmaril/Prelude/PointerMeta/Examples.lean)
has a bare callback arm and a record arm containing a callback. Both
arms have one field. Their direct and indirect paths are respectively
`[(0, 0)]` and `[(1, 0)]`. The enclosing union is indirect.
[Path laws](../../Silmaril/Prelude/PointerMeta/Paths.lean) prove exact
membership, lexicographic order and uniqueness. `stored_free_iff_paths`
requires a free tag and empty pointer **and** unknown lists.

For a fixed array, `elem.array n` classifies stored elements. At length
zero it is free even if the element type is unknown. `elem.nested`
classifies a declared element under a by-value layer regardless of
length. A flexible tail may have a pointer-bearing declared element
and still occupy zero slots in the fixed header. Choose the interpretation
explicitly when writing a schema adapter.

## Certify the selected interpretation

`[PointerFree T]` carries a proof of `pointerInfo T = .free`.
Use `PointerFree.free T` to recover it, `PointerFree.ofFree T h` to
supply it, or `pointerFree? T` to check at run time. The
[finite table laws](../../Silmaril/Prelude/PointerMeta/Thms.lean) and
[shape laws](../../Silmaril/Prelude/PointerMeta/ShapeThms.lean)
state the exact conditions for freedom and containment.

Import [Full](../../Silmaril/Prelude/PointerMeta/Full.lean) for
`[PointerMeta.Full T ι]` or `[PointerMeta.FullIn abi T ι]`. A schema
supplies `Leaves ι` to classify its leaf IDs. The C scalar table is
included. The check uses the particular providers captured by
[CTypeLike](../../Silmaril/Prelude/CReflect/Typed.lean). It compares
the storage policy, every effective field classification, the aggregate
summary and the selected root tree. It also checks the **type** of a stored
tag and of each independently laid-out alternative. Labels, packing and coincident
offsets do not change a leaf's identity.

The two policy checks answer different questions.

- `policyOf b r` uses `TagInfo (tagType? b)`, which looks up `Child Code`
  for an enum code or union tag. In a generic declaration, keep
  `[Child Code]` as a parameter. An unresolved lookup yields `.unknown`.
- `treePolicy b r` classifies the selected tag provider’s leaves.
  Both policies must equal `Children.policy`, even if a pointer in
  another part of the object already determines the root summary.

For a union with `ArmProviders.variant v = some ref`, supply
`ArmInfo T` with evidence indexed by the declared alternative’s type.
Its classification must equal that of `ref.tree`. Under one by-value
layer it must also equal the summary of the arm’s fields. For a
one-field arm whose type is its field type, the [Choice
example](../../Silmaril/Prelude/PointerMeta/Examples.lean) reuses
`Children.child`. Missing arm evidence yields `.unknown`. Grouped
tuple arms (`none`) use the checked fields. A record’s singleton
alternative and a tag-only enum’s erased alternatives need no
independent evidence.

The [stored-slot regressions](../../Silmaril/Prelude/PointerMeta/StoredExamples.lean)
use a pointer declaration and an unannotated type with exactly the
tree of `UInt64`. The integer leaves alone cannot certify either
type as free in a tag or independent arm. `PointerFree T` by itself
checks only the selected classification. Require **both** `PointerFree`
and `Full` (or `FullIn`) to conclude freedom for the selected storage.

Instance search can discharge checks that reduce to true, even with an
abstract ABI when the classifications are independent of leaf geometry.
For symbolic tables, supply an `Agrees` proof via `Full.ofAgrees` or
`FullIn.ofAgrees`. Use `Full.agrees` or `FullIn.agrees` to recover it.
`Agrees.field` specializes the finite check to a typed position.
[FullThms](../../Silmaril/Prelude/PointerMeta/FullThms.lean) exposes
`Agrees.arm` for a selected independent provider. With `[PointerFree T]`,
`Agrees.tag_free`, `Agrees.payload_free` and `Agrees.arm_free` prove
freedom for the stored tag, each stored field summary and each selected
independent arm, respectively.

Agreement may include unknown metadata. It does not imply
`PointerFree`, runtime pointer-width compatibility, ownership, validity
of an address or permission to dereference it. The raw table and
typeclass interfaces are extensible. Claims are relative to the
selected schema and typed dictionaries. Supply truthful declarations
and preserve the selected dictionaries when passing proofs to generic code.

## Run the checks

```sh
lake build --wfail +Silmaril.Prelude.PointerMeta.Axioms
lake env leanchecker --fresh Silmaril.Prelude.PointerMeta.Axioms
```
