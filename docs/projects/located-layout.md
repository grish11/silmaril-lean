# Object locations and alignment

Import [`Silmaril.Prelude.LocatedLayout.Thms`](../../Silmaril/Prelude/LocatedLayout/Thms.lean)
and open `Silmaril` and `Silmaril.LocatedLayout`. Geometry works without a
codec, a byte image, or an allocated buffer. Addresses are unbounded natural
byte counts. There is no claim about pointer validity or machine overflow.

## Place an object

`Silmaril.LocatedLayout` pairs a [layout](object-layout.md) with an
`AlignedNat` base, even when size is zero. `at? l n` checks divisibility,
while `AlignedNat.roundUp l.alignment n` finds the first admissible base at
or after `n`. `x.byte i` takes a `Fin x.layout.size` and returns a
`Location x.layout`. Its address is the base plus the relative byte index.
Only the base has the object's alignment. Each address in the half-open
object span corresponds to exactly one index.

Use `Based T` to retain an offset provider and its aligned base together.
`LayoutLike` supplies the geometry, `OffsetSet.HasFiniteOffsets` enumerates
relative spans, and `BoundedOffsets` certifies that both endpoints fit.
`LocatedLike` supplies the base. `origin` and `absolute` work for custom
carriers with these interfaces.

* A finite provider with no layout override defaults to alignment one and
  the maximum span stop, or zero for the empty set. `minimal_le_iff` proves
  this is the least width that contains the spans. A marker of length zero
  at the exclusive end fits.
* To give spans an explicit geometry, use `Offsets.of? l xs` or supply the
  bounds proof to `Offsets.of`. `Located l` abbreviates `Based (Offsets l)`.
* `Based.at? xs n` checks the base. `absolute` translates every span by
  that base, preserving coverage and disjointness. `Based.move` translates
  by an aligned displacement. Membership in the relative set is unchanged.

The [C record adapter](../../Silmaril/Prelude/LocatedLayout/CLayout.lean)
keeps the resolved record, including tail padding and declaration indices.
`Based.member` gives the enclosing base plus the field offset and proves
alignment for the effective member layout. Union arms can overlap or share
identical spans. For packed records the effective alignment may be one.

```lean
module
import Silmaril.Prelude.LocatedLayout.CLayout
import Silmaril.Prelude.CLayout.Examples

open Silmaril Silmaril.LocatedLayout

def packet := (CLayout.Examples.envelope false).defaultLayout
def placed : Based (CLayout.Layout 4) := ⟨packet, ⟨4096, by decide +kernel⟩⟩

example : (placed.member 2).span = ⟨4120, 32⟩ := by decide +kernel
example : (placed.member 2).span.Within (origin placed).span := placed.member_within 2
```

## Choose a base requirement

Each wrapper retains a `.value` and the original byte width. For an existing
alignment `b` and a positive requirement `a`, use the following rules.

| Wrapper | Resulting alignment |
| --- | --- |
| `Fixed a T` | `a` |
| `MinAligned a T` | `lcm b a`, the least common strengthening |
| `MaxAligned a T` | `gcd b a`, the greatest common weakening |
| `Unaligned T` | 1 |

Positive literals work directly. Use `Alignment.ofNat?` to check a runtime
number. The partial order compares divisibility. For powers of two, the
minimum requirement gives numeric maximum and the maximum gives numeric
minimum. For 4 and 6 the results are 12 and 2. `Above l a`, `Below l a`
and `IsUnaligned l` express the corresponding layout properties.

`layoutOf (PageAligned T)` preserves the selected default width of `T`.
`layoutIn abi (PageAligned T)` requires both the explicit layout of `T`
and a `BoundaryPolicy abi`. The x86-64 Linux policy supplies minimums of
64 bytes for `CacheAligned`, 4096 for `PageAligned`, 2 MiB for
`LargePageAligned` and 1 GiB for `HugePageAligned`. These are placement
choices. The [examples](../../Silmaril/Prelude/LocatedLayout/Examples.lean)
include a profile with a 16 KiB page. A literal requirement needs no
boundary policy. Both partial queries propagate opaque, unknown and
invalid-alignment errors without constructing total geometry.

`stride l` rounds the width up to the least aligned spacing. For instance,
`MinAligned 6 UInt32` on x86-64 has size 4, alignment 12 and stride 12.
No padding bytes are appended. Changing the base contract does not
recompute a C record, authorize a native load, or change C array semantics.

## Compare layouts and transport images

`LayoutOnlyIso g h` gives a value equivalence preserving width pointwise.
`Realigned.iso`, `isoIn` and `dynamicIso` cover default, explicit and
value-dependent geometry. A stronger layout admits only bases admitted by
the weaker one. The [implication laws](../../Silmaril/Prelude/LocatedLayout/Iso/Thms.lean)
prove both directions of this characterization. Mutual implication gives
equal layouts. `Location.weaken` keeps the address.

The optional [representation bridge](../../Silmaril/Prelude/LocatedLayout/Rep/Thms.lean)
converts to the more general `LayoutIso` and accepts one with a width proof.
Given a [byte model](layout-representations.md), `pull` constructs a model
with exactly its valid images and mask at the corresponding value. Selectors
return the original bytes. A model permits unmarked bytes to vary freely.
Its mask may also mark bytes that can vary freely. `Precise` certifies that
changing each marked, in-range byte can invalidate an image.
`pull_precise_iff` and `pull_noPadding_iff` show that each property holds
after transport exactly when it held before. No claim is made about unrelated
models of equal width. The [examples](../../Silmaril/Prelude/LocatedLayout/Rep/Examples.lean)
show an unaligned tag with padding and a page-aligned reserved byte whose
conservative mask remains imprecise.

## Verify

From the repository root with the pinned toolchain, run the examples,
transitive axiom audit, [compiler fixtures](formats/c-layout.md) and kernel
replay. Replay rechecks each selected module over its compiled imports.

```bash
set -e
lake build --wfail +Silmaril.Prelude.LocatedLayout.Axioms
tests/formats/c-layout/check.sh
for f in $(git ls-files 'Silmaril/Prelude/LocatedLayout/*.lean' 'Silmaril/Proofs/Prelude/LocatedLayout/*.lean'); do
  m=${f%.lean}
  SILMARIL_REPLAY_MODULE="${m//\//.}" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```
