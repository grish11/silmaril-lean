# Fixed-width niches

A **niche** is a byte pattern of the declared width that represents no value
of a type. For example, `00 d8 00 00` is a four-byte little-endian surrogate
and is excluded for `Char`. The three-byte input `00 d8 00` also fails decoding,
but its length disqualifies it as a niche.

## Choosing an import

| Need | Header |
| --- | --- |
| Scalar restrictions and C storage types, without codecs | [Niche.Types](../../../Silmaril/Prelude/Niche/Types.lean) |
| Default or explicit ABI geometry, including parent overrides | [Niche.Layout](../../../Silmaril/Prelude/Niche/Layout.lean) |
| Blob images, checked decoders and exclusions | [Niche.Thms](../../../Silmaril/Prelude/Niche/Thms.lean) |
| Width certificates for generic C fields | [Niche.CWidth](../../../Silmaril/Prelude/Niche/CWidth.lean) |
| Fixed models, selectors and agreement with Blob | [Niche.Representation](../../../Silmaril/Prelude/Niche/Representation.lean) |
| Virtual pointer domain, checks and conversions | [Pointer.Defs](../../../Silmaril/Machine/VirtualAddress/Pointer/Defs.lean) |
| Pointer niches or layout isomorphism | [Pointer.Thms](../../../Silmaril/Machine/VirtualAddress/Pointer/Thms.lean) or [Pointer.Representation](../../../Silmaril/Machine/VirtualAddress/Pointer/Representation.lean) |

## What is certified

`IsNiche T b` checks the width and excludes **every** Blob image of every value.
`HasNiche T` gives a concrete `sentinel`, its `excluded` proof and a proof
that `T` is inhabited. It does not specify an encoding for `Option T`.
For a fixed model, `LayoutRep.Excluded` uses the model's own validity relation.
`LayoutRep.excluded_iff` transports exclusions given width and image agreement.

| Carrier | Excluded words | Selected witness |
| --- | --- | --- |
| `Char` | U+D800 through U+DFFF and words above U+10FFFF | `0xD800` |
| `NonZero T` | zero | zero |
| `Interior T` | both numeric endpoints | lower endpoint |
| `NonNull T` | parent exclusions and `Null.null` | null |

The integer rows use the full signed and unsigned 8-, 16-, 32-, 64- and
128-bit little-endian codecs. For example, `Interior Int8` admits zero and
excludes −128 and 127. `Interior UInt8` excludes 0 and 255. Custom carriers
can supply `Zero`, `IntegerBounds` or `Null`. A restriction needs only its
predicate to form a type. Its concrete niche instance also needs a live
restricted value and a lossless fixed-width parent codec so an admitted
value cannot share the excluded value's bytes.

`ByteStruct.decode_bytes` proves the value round trip. `ScalarChar.decode_eq_some`
and `Restricted.decode_eq_some` prove exact reproduction of accepted bytes
for scalars and integer restrictions. `isNiche_iff_none` then characterizes
all excluded byte arrays by width and decoder rejection. See
[Unicode scalar framing](unicode-framing.md) for migration from the old
UTF-8 scalar default. C plain `char` remains a distinct one-byte leaf.

For a polymorphic `@[c_struct]` field, `Niche.Representation` also imports
the width certificates. On any profile `abi`, `ByteStruct.CWidth abi Char`
uses the certificate for `UInt32`. A restriction uses its parent's certificate,
including through nested wrappers. A profile whose C leaf has a different
size can still describe geometry, but cannot supply that certificate.
The [generic examples](../../../Silmaril/Machine/VirtualAddress/Pointer/Generic.lean)
exercise packed and i386 records and reject a mismatched profile.

## Virtual pointers

The `VPtr`, `LPtr` and `HPtr` names select both canonical halves, only the
low half or only the high half of the [virtual address domain](../systems/compositional-isa/virtual-address.md).
Each has widths 48, 57 and 64, with optional `Interior` and then optional `?`
suffixes. For nonzero words, `Ptr.accept` uses the address range and endpoint
policy directly. `Interior` additionally removes the all-ones word.
Only the `?` forms admit zero, including high-half and interior forms.

At width 48 the low half ends at `0x00007fffffffffff`. The high half starts at
`0xffff800000000000`. Width 57 uses bit 56 for sign extension. At width 64
the halves meet, so `VPtr64?` admits every eight-byte pattern.
`Ptr.full64_no_niche` proves this exception. `VPtr64` excludes just zero.

`Ptr.ofUInt64?` checks the original word without masking.
`Ptr.ofNonNull` and `Ptr.toNonNull` are inverse maps preserving raw bytes.
`Ptr.nonNull_modelIn` identifies the whole model under this isomorphism,
including its mask. Storage follows `UInt64`, even on i386 where a native
C pointer has four bytes. These are numerical constraints only. They imply
nothing about provenance, allocation, mapping, alignment of a referent or
permission to dereference a word.

```lean
import Silmaril.Machine.VirtualAddress.Pointer.Representation
open Silmaril Silmaril.Machine.VirtualAddress

example : (layoutOf VPtr48).toPair = (8, 8) := rfl
example : (layoutIn ScalarABI.Target.i386SysV VPtr48).toPair = (8, 4) := rfl
example : LayoutIso (NonNull VPtr57?) VPtr57 := inferInstance

example (abi : ScalarABI.Target) :
    LayoutRep.Excluded (layoutRepIn abi Char) (HasNiche.sentinel (T := Char)) :=
  (ScalarChar.excluded abi _).2 HasNiche.excluded
```

## Checks

The [regressions](../../../Silmaril/Machine/VirtualAddress/Pointer/Examples.lean)
cover both sides of the scalar and pointer boundaries. The axiom audit
checks declarations by owning module against the repository ceiling.

```sh
lake --wfail build +Silmaril.Machine.VirtualAddress.Pointer.Axioms \
  +Silmaril.Prelude.Unicode.Examples +Silmaril.Prelude.Image.Axioms \
  +Silmaril.Formats.Unicode.Framing.Examples
lake env leanchecker --fresh Silmaril.Machine.VirtualAddress.Pointer.Axioms
```
