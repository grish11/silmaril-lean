# Punning by a common byte image

Can the same bytes represent two values? [Pun](../../Silmaril/Prelude/Pun/Defs.lean)
asks for one complete `ByteArray` valid for both models. Equal widths follow.
Neither equal alignment nor a codec is required. [ABI.SameLayout](layout-abi.md)
compares size and alignment alone.

## Choose the representations

The general form in namespace `Silmaril` is `Pun s t x y`, where
`s : LayoutRep.Model S gs` and `t : LayoutRep.Model T gt`. Both geometry
and the marked-byte mask can vary with the value. `dynamicPun x y` uses
`HasDynamicLayoutRep`. For fixed geometry, the same definition specializes
to the following names.

| Relation on explicit models | Default | Explicit ABI |
| --- | --- | --- |
| `Pun s t` | `pun` | `punIn abi` |
| `Pun.Compatible s t` | `compatiblePun` | `compatiblePunIn abi` |
| `Pun.Conservative s t` | `conservativePun` | `conservativePunIn abi` |
| `Pun.Zeroizing s t` | `zeroizingPun` | `zeroizingPunIn abi` |

Defaults use `layoutRep T` (x86-64 Linux for the integer instances).
An explicit profile uses `layoutRepIn abi T` even when a type overrides its
default. To cross profiles, pass two models explicitly.

```lean
module
import Silmaril.Prelude.Pun.Thms
import Silmaril.Prelude.LayoutRep.Scalar
open Silmaril

example : punIn ScalarABI.Target.i386SysV (255 : UInt8) (-1 : Int8) :=
  ⟨_, rfl, rfl⟩

example : conservativePun (65535 : UInt16) (-1 : Int16) :=
  ⟨⟨_, rfl, rfl⟩, fun _ _ => rfl⟩
```

## Which bytes can change?

Only in-bounds mask bits count. Compatibility requires target marks to be
a subset of source marks. Conservativity requires equality. A model can
overestimate which bytes matter. Require `Model.Precise` for an exact
characterization. [The laws](../../Silmaril/Prelude/Pun/Thms.lean) give

```text
Conservative → Compatible → Zeroizing → Pun
```

`Compatible.replace` allows arbitrary changes to the source padding of a
common witness. Another valid source image could differ on marked bytes
too. Even a sound selector need not choose a common witness.

[The executable criteria](../../Silmaril/Prelude/Pun/Masked/Thms.lean)
cover `Model.ofBytes` by equality and `Model.ofMasked` by equal widths and
agreement on the intersection of the masks. For the latter, the proof
fills source padding from the target representative. For a zeroizing pun,
it fills that padding with zeros and checks target validity.

Consider the [two-byte bare union](../../Silmaril/Prelude/Pun/Tests.lean).
The short member marks only byte 0. The wide member marks both.

| Source → target | Plain | Zeroizing | Compatible | Conservative |
| --- | --- | --- | --- | --- |
| `short 42 → wide 42 1` | yes | no | no | no |
| `short 42 → wide 42 0` | yes | yes | no | no |
| `wide 42 1 → short 42` | yes | yes | yes | no |
| `wide 42 0 → wide 42 1` | no | no | no | no |

The short member links two disjoint images, so plain puns are symmetric
but need not compose. If the target requires marker byte 1, zeroing byte
1 leaves **no valid target**. Clearing padding never repairs marked bits.

## Keep padding or constrain it to zero

[Padded T](../../Silmaril/Prelude/Pun/Padding/Defs.lean) stores a value
and a byte for each unmarked offset. `Pun.WithPadding.capture` saves the
padding of a valid image. `Zeroized T` also proves each stored byte zero.
Use `Pun.WithZeros.of x` to construct it. The new models mark every byte,
including the newly constrained ones. Use `PaddedIn abi T` and
`ZeroizedIn abi T` for profile-specific slots, or `Pun.WithPadding m`
and `Pun.WithZeros m` for any model.

[Three operations](../../Silmaril/Prelude/Pun/Padding/Thms.lean) differ.

- `zeroizing_iff` identifies clearing **source** padding before the pun
  with a plain pun from the zeroized source.
- `zeroized_target_iff` requires **target** padding to be zero in the
  common witness. This is the reversed zeroizing test.
- `write_zeroized` clears **target** padding after a successful pun.
  For `wide 42 1 → short 42` this writes `[42, 0]`. The output no
  longer represents the original wide member.

`ZeroBytes l` admits only the all-zero image. `AnyBytes l` wraps the
quotient of width-correct arrays by the universal relation. Every such
array represents the same value and its entire mask is clear. Both use
the supplied alignment, including at size zero.

## Totality and uniqueness

`Pun.Total R` requires a nonempty source type and some related target
for **each source value**. `AlwaysCompatible s t` and
`AlwaysConservative s t` additionally check **every** plain pun.
These classes make no claim that every valid source image is accepted.

`PartialInjection R` requires at most one target per source and at most
one source per target. `Injection R` adds totality. `Bijection R` adds
coverage of every target. Instantiate them on the relation of interest,
such as `Pun s t` or `Pun.Zeroizing s t`. They certify graphs in
`Prop` and supply no executable decoder. In the tests, a protocol with
one legal opcode embeds into byte arrays. The reverse relation has both
uniqueness properties but fails totality on an invalid opcode.

## Addresses and copies

[Transfer](../../Silmaril/Prelude/Pun/Transfer/Thms.lean) uses absolute
byte addresses. `At` requires the least common multiple of the alignments
to divide the actual address. Alignments 2 and 3 both allow address 12.
`Across` checks the two typed accesses separately, e.g. at 10 and 9.
Use `across_of_aligned` with two certified `AlignedNat` bases or
`at_of_join` with one base aligned to `Alignment.join`. For an interior
access, check the base plus the offset. A base of 12 is aligned to four
bytes, but the byte at offset 1 has address 13.

Raw byte transfers require bounds. [Blob edits](../../Silmaril/Prelude/Blob/Edit/Thms.lean)
give `memcpy?` for two independent buffers, `memcpyWithin?` for disjoint
ranges in one buffer, and `memmove?` for possibly overlapping ranges.
`copy_valid_iff` tests target validity on the exact pre-copy source
slice. None of these numeric or image facts establishes provenance,
lifetime, legal aliasing or memory safety.

## Verify

Run in Bash with the pinned toolchain. The build checks the examples,
including `Pun.Tests.regression_passes`, and prints transitive axiom
dependencies. The [kernel driver](compiler-explorer.md#kernel-replay-driver)
replays each named module on top of its imports.

```sh
set -e
lake --wfail build +Silmaril.Prelude.Pun.Axioms
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.Pun Silmaril.Proofs.Prelude.Pun"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean -DwarningAsError=true "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean -DwarningAsError=true "$driver" <<<"$modules"
```
