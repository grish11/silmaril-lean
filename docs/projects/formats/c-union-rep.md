# Active bytes and discriminators for C unions

[Frame](../../../Silmaril/Prelude/CUnion/Rep/Frame.lean) and
[Build](../../../Silmaril/Prelude/CUnion/Rep/Build.lean) construct a
`LayoutRep.Fixed T l` from two models. Supply the header model and the
model of the active payload, whose geometry can depend on the value.
The models can have multiple valid images and nested padding.
Neither needs an encoder.

## From placement to valid images

Use `Frame.ofUnion` with the resolved union layout, its kind proof, the
arm projection and an active model indexed by the selected member.
`Frame.ofTagged` additionally takes the enclosing struct layout, proofs
that its first slot starts at zero and its second slot stores the union,
and the tag model. The library derives the size bounds and ordering from
[C layout](c-layout.md). The more general `Frame` constructor needs the
bounds explicitly.

With a declaration that provides `Reading.variant`, `Reading.payload` and
`Reading.record`, resolve both records at the **same** ABI. For a tag-first
object with a UInt8 tag, the following is the default x86-64 pattern.
`data` is an explicitly supplied model for the arm indexed by
`Reading.variant x`.

```lean
open Silmaril Silmaril.CUnion Silmaril.LayoutRep

abbrev inner := Reading.payload.defaultLayout
abbrev outer := Reading.record.defaultLayout
def code := Reading.tagValue ∘ Reading.variant

def frame : Frame Reading (layoutOf Reading) :=
  Frame.ofTagged inner rfl Reading.variant data outer rfl rfl rfl
    ((layoutRep UInt8).comap code)

instance : HasLayoutRep Reading := ⟨frame.model⟩
```

For another profile use `record.layout abi` and `payload.layout abi`
with matching submodels and install `HasLayoutRepIn abi Reading`.
`frame.model` checks the whole width and both slices. It translates the
payload mask to its placed offset. The unused union bytes, placement gaps
and tail padding are unconstrained. The proofs establish existence, exact
width and padding invariance. Given selectors for both parts,
`frame.selector` constructs one valid image, filling outer padding with
zeros. This choice does not narrow the validity relation.

## When do bytes identify an arm?

[Disjoint](../../../Silmaril/Prelude/CUnion/Rep/Defs.lean) requires a common
valid image to imply the same arm. It allows ambiguity within an arm.
`disjoint_iff` characterizes this property by existence of a
`Discriminator` recovering the arm on every valid image. The existence
proof uses classical choice. For execution, supply a reader and prove
`recovers`. Readers can return a tag on malformed inputs. They are not
whole-object validators.

`FixedTag` restricts the reader to a slice with a fixed offset and size.
The bounds ensure extraction never truncates a valid image. A prefix
reader for the integer codes and a proved inverse tag table give

```lean
def reader : FixedTag frame.model Reading.variant :=
  frame.fixedTag (.ofCode Reading.variant Reading.tagValue Reading.tags.index?
    Reading.tags.index_value tagReader)
```

Here `tagReader : Discriminator frame.prefixModel code` must justify the
integer byte order and the code on every valid prefix. The same constructor
accepts a C enum's encode, decode and decode-encode law.
`reader.discriminator.disjoint` rules out cross-arm puns.
`Disjoint.unique` additionally requires uniqueness inside each arm.

## Overlap and equality

The [examples](../../../Silmaril/Prelude/CUnion/Rep/Examples.lean) model a
one-byte reading and a little-endian two-byte reading. In a bare union,
the short zero can use either `00 00` or `00 01`. The wide values 0 and
256 each share an image with the short zero, but share no image with each
other. Taking the transitive closure of overlap would identify them.

`Pun m m x y` asks whether there is a common valid image.
`Frame.pun_of_parts` builds one from shared subimages. The converse for
payloads requires equal active widths. These relations confer no permission
to access an inactive C member or dereference a stored pointer.

[View](../../../Silmaril/Prelude/CUnion/Rep/Thms.lean) quotients a fixed
model by equality of **all** valid images and in-range masks. Both descend
to the quotient, preserving puns. `View.project` descends any disjoint
arm projection. `precise_view_eq` shows that the validity relation alone
determines equality when the mask is precise. A conservative mask can
mark extra bytes, so dropping that condition in general would make the
quotient's mask ill-defined. No canonical representative or selector
is presumed for a quotient.

## Checks

```sh
lake build --wfail +Silmaril.Prelude.CUnion.Rep.Axioms
tests/formats/c-union-rep/check.sh
for m in Silmaril.Prelude.CUnion.Rep.{Defs,Thms,Frame,Build,Examples} Silmaril.Proofs.Prelude.CUnion.Rep.{Frame,Laws}; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit 1
done
```

The [host probe](../../../tests/formats/c-union-rep/Compare.lean) compares
the tag and marked bytes of both arms with GCC and Clang on Linux x86-64.
It reads the C object through an unsigned character pointer and skips
padding.
