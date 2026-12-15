# Layout-indexed byte representations

Start with [geometry](../../Silmaril/Prelude/Layout/Defs.lean) if you only
need size and alignment. A type can have geometry even if no value, byte
image or codec is available. The default profile for C types is Linux x86-64
System V unless the type selects another layout.

## Choose an image policy

The [core definitions](../../Silmaril/Prelude/LayoutRep/Defs.lean) provide
three ways to select the same kind of relational model.

| Geometry | Provider | Model |
| --- | --- | --- |
| `layoutOf T` | `HasLayoutRep T` | `layoutRep T` |
| `layoutIn abi T` | `HasLayoutRepIn abi T` | `layoutRepIn abi T` |
| `LayoutLike.layout x` | `HasDynamicLayoutRep T` | `HasDynamicLayoutRep.model` |

An explicit `LayoutRep.Model T g` works without any of these instances.
Every value admits an image, and every valid buffer has exactly the size
given by `g`. The type itself may be empty. The model carries no address
and makes no claim about allocation, pointer provenance, or the legality
of reading one C object through another type.

`Selector M` optionally supplies an executable representative and a proof
of membership. Neither uniqueness nor a decoder follows. `M.comap f`
pulls back the interpretation along a value map, for example a subtype
projection. `M.reindex` requires pointwise equality of the whole geometry.
Both operations transport selectors. Matching widths alone do not justify
reusing a codec across ABIs.

## Which bytes matter?

`M.mask x i` is a Boolean at a byte offset. Only in-range bits count.
`M.meaningful` and `M.padding` both return false outside the object.
Even with fixed geometry, an active union member can change the mask.

* `M.padding_irrel` permits simultaneous changes to any unmarked bytes
  at fixed length. A conservative mask may mark too many bytes.
* `M.Precise` proves that changing each marked byte alone can invalidate
  some image of that value. With this certificate, `meaningful_iff`
  characterizes exactly the essential bytes. Require it on a source
  before interpreting inclusion of a target mask as evidence that the
  target consumes no actual source padding.
* `M.NoPadding` requires precision and a mark at every in-range byte.
  This is relative to the declared image relation. It does not say that
  every bit pattern is valid or that every bit of a marked byte matters.

The [constructors](../../Silmaril/Prelude/LayoutRep/Thms.lean) support
both a singleton policy (`ofBytes`) and all fillings of the unmarked bytes
of a representative (`ofMasked`). Both policies have precise masks.
Zero-filled gaps in a chosen representative are insufficient evidence
for a singleton policy on an object with unspecified padding.

## Typed fields and alternative layouts

The [schema adapter](../../Silmaril/Prelude/LayoutRep/Struct/Thms.lean)
takes `Members L`, one mask per captured field. Its `model` admits exactly
`L.Valid` and uses `L.encode` as a selector. Its `fixed` form uses the
width and alignment of a static schema. Each query walks the placed rows
and translates an enclosing byte offset into field coordinates.

Use `FieldMask.ofModel` with an equivalence to the field's captured image.
`FieldMask.retainAll` is an explicit conservative choice for an opaque field.
There is no automatic claim that a whole field span is meaningful.
`Members.precise` is available if all images of each field agree at its
marked bytes. `Members.noPadding` suffices when captured field images are
unique and there are no outer gaps. A canonical field policy can itself
fix padding bytes. To model an object whose inner gaps may vary, capture
the full nested image and propagate its mask.

`LayoutIso T U` is a bijection on values. It imposes no equality on their
layouts or images. `PlatformLayout abi T` selects the explicit profile.
Its partial layout query preserves the profile's result, including an
opaque-type error. A partial provider alone cannot supply a total layout.
`HasPackedLayout T` designates a representation with a proof of
`NoPadding`. `Packed T` selects it. `IsPacked T` says the default has
the same geometry and valid images, which implies `IsPacked.noPadding`.
A padding-free scalar can retain its natural alignment.

The [integer adapter](../../Silmaril/Prelude/LayoutRep/Scalar.lean) uses
the existing [little-endian codecs](byte-struct-codecs.md) for signed and
unsigned 8–128-bit integers on the three x86 profiles. The 128-bit
carriers use the Rust scalar table. The [Blob adapter](../../Silmaril/Prelude/LayoutRep/Blob.lean)
provides explicit image and size dictionaries, fixed and dynamic byte
buffers, and typed-field instances for the two wrappers. It leaves an
existing carrier's Blob interpretation alone.

The [executable examples](../../Silmaril/Prelude/LayoutRep/Examples.lean)
use a one-byte tag followed by a 64-bit stamp.

| Interpretation | Stamp offset | Size | Alignment |
| --- | --- | --- | --- |
| Default | 8 | 16 | 8 |
| i386 System V | 4 | 12 | 4 |
| Distinguished packed | 1 | 9 | 1 |

Packing an envelope around the default header retains its seven internal
padding bytes. Other examples include a variable-length checksummed
packet and a four-byte payload with externally selected byte and word
variants. The payload makes no promise of recovering the variant.

## Verification

From the repository root, use Bash with the pinned toolchain. The
[axiom audit](../../Silmaril/Prelude/LayoutRep/Axioms.lean) allows only
`propext`, `Classical.choice` and `Quot.sound`. The [replay driver](compiler-explorer.md#kernel-replay-driver)
checks the stored declarations of each selected module over its imports.

```sh
set -e
lake build --wfail +Silmaril.Prelude.LayoutRep.Axioms +Silmaril.Prelude.ByteStruct.Axioms
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.LayoutRep Silmaril.Proofs.Prelude.LayoutRep"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean "$driver")
lake env xargs -P4 -I% env LEAN_NUM_THREADS=1 SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```

To run the same byte and mask regression as a native executable, use a
temporary Lake configuration so the library needs no executable target.

```sh
set -e
d=$(mktemp -d)
cp lakefile.toml "$d/lakefile.toml"
printf '\n[[lean_exe]]\nname = "layout_test"\nroot = "LayoutTest"\nsrcDir = "%s"\n' "$d" >> "$d/lakefile.toml"
cat >"$d/LayoutTest.lean" <<'LEAN'
module
import Silmaril.Prelude.LayoutRep.Examples
public def main : IO Unit := do
  unless Silmaril.LayoutRep.Examples.regression do
    throw (IO.userError "layout representation regression")
LEAN
lake -f "$d/lakefile.toml" build --wfail layout_test
.lake/build/bin/layout_test
```
