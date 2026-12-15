# ELF main header images

Import [Images.Thms](../../../Silmaril/Elf/CAbi/Header/Images/Thms.lean) for
carriers or [Category.Thms](../../../Silmaril/Elf/CAbi/Header/Category/Thms.lean)
for the functors. Both use the namespace `Silmaril.Elf.CAbi.Header`.
The [consumer examples](../../../Silmaril/Elf/CAbi/Header/Category/Examples.lean)
include a mixed-width relation, a big-endian header with nonzero padding,
malformed selectors and a file with two distinct raw prefix lengths.

## Read just the first six bytes

At the start of a file, read the four magic bytes, `EI_CLASS` and `EI_DATA`.
The [executable probe](../../../Silmaril/Elf/CAbi/Header/Wire/Defs.lean)
needs no snapshot, full header or category imports.

```lean
import Silmaril.Elf.CAbi.Header.Wire.Defs
open Silmaril.Elf.CAbi.Header

def identify (file : IO.FS.Handle) : IO (Option (ByteOrder × Nat)) := do
  let bytes ← file.read 6
  return (probe? bytes).map fun fmt => (fmt.order, fmt.size)
```

The handle advances by the number of bytes read. For a larger buffer,
`probe?` ignores the suffix. For indexed access, use `probeAt?` with a
function of type `Nat → Option Byte`. Bad magic, any missing byte or an
unknown selector yields `none`. Each byte order is possible for either
class. The result gives the **expected** standard main header size
(52 or 64 bytes). It does not check that the file has that many bytes,
read the declared `e_ehsize`, or establish validity.
The existing `parseLE` reads ELF64 little-endian fields only and does not
check either selector. Use it only for that layout and byte order.

The [probe laws](../../../Silmaril/Elf/CAbi/Header/Wire/Thms.lean)
characterize success and rejection, prove independence from offsets ≥ 6,
and show that a valid header prefix agrees on layout, data tag and
`e_ehsize`. The pilot's first six bytes are `7f 45 4c 46 02 01`.
`probe_six` and `probe_blob` both give ELF64 little-endian.

## What the bytes establish

[Shaped](../../../Silmaril/Elf/CAbi/Header/Wire/Defs.lean) tags an
`Elf32_Ehdr` (52 bytes) or the existing `Elf64_Ehdr` (64 bytes).
The [gABI layout](https://gabi.xinuos.com/elf/02-eheader.html) uses narrower
slots for `e_entry`, `e_phoff` and `e_shoff` in ELF32. The encoder uses
the slot widths in the record even when `EI_CLASS` disagrees. It copies all
16 identification bytes, including the seven padding bytes, and writes
each numeric field separately. `EI_DATA=2` selects big-endian, `1`
little-endian. For any other value, the raw slots simply store the bytes
in little-endian order. This convention is reversible and makes no claim
about the intended interpretation.

| Predicate | Requirements |
| --- | --- |
| `AnyShape` | Either explicit layout, unrestricted field values |
| `Shaped.Recognized` | Matching class and supported data encoding |
| `Shaped.Valid` | Recognized, ELF magic, both versions current, matching header size |
| `Shaped.LinuxX86_64SysV` | ELF64 layout and class, little-endian, machine 62, OSABI 0, ABI version 0 |

Validity here ignores padding and imposes no table, file size, machine or
file type policy. The System V target is independent of validity. OSABI 0
does not identify Linux. The existing `HasLinuxAbi` predicate requires
OSABI 3, so the two profiles are disjoint.

[Encoding injectivity](../../../Silmaril/Elf/CAbi/Header/Wire/Thms.lean)
applies to **exact** blobs. `Shaped.Prefix` checks a segment at offset zero,
allowing an arbitrary suffix. Prefixes agree if the layout is fixed, or if
both headers are recognized. `validPrefix_iff` connects the segment to
shared framing. `ValidHeader` is prefix-free. `FileHeader f` carries a valid
header and evidence for its prefix of `f`, and has at most one inhabitant.

## Carriers and categories

`Headers H` certifies equality of the blob images with the encodings of
**all** raw images. Empty and multiple images are allowed. Under
`Specific H`, `project h` is the unique header. `fields h` exposes all
slots, zero-extending narrow addresses and offsets. `numeric h` gives
the slice reader's numeric record. `Specific32` and `Specific64` supply
`project32` and `project64` with proofs that tagging the result recovers
`project h`. The shared [membership theorems](../../../Silmaril/Prelude/Header/Thms.lean)
apply to the original image relations of the carrier.

`Blob.byteLength` on a predicate view reads the layout without serializing
the header. `ValidHeader` supports both sizes. Views restricted by `Width`,
`AtWidth`, `Shaped.LinuxX86_64SysV` or `AtSysV` have a fixed `Blob.Sized`
instance. `View.byteLength_eq` identifies either measure with the projected
layout size. A file-specific view can opt in with `View.sized` once its
width is proved, as the pilot does for its 64-byte main header. These
instances certify the existing entire blob image.

[Specific and Headers](../../../Silmaril/Elf/CAbi/Header/Category/Defs.lean)
each name `All`, `Valid`, `All32`, `Valid32`, `All64`, `Valid64`,
`AllSysV` and `ValidSysV`. The latter namespace takes a membership mode
(`preserve`, `reflect` or `exact`). Every possible image must meet the
restriction, so empty images belong to every restriction. Carriers in
these categories share the raw type's universe. The unbundled traits also
accept carriers in higher universes.

`widthIso P w` identifies the width restriction with a full subcategory
inside `P`. `sysVIso P` does the same inside ELF64. Use `AnyShape` or
`Shaped.Valid` for `P`. These are isomorphisms in `Cat`, with the original
bundles and functions unchanged. The inclusion laws, `valid_width`,
`valid_sysV` and `toHeaders_inclusion` are equalities of functors.
The specific terminal objects are the raw record and the predicate views.
The [shared relational terminals](../../../Silmaril/Prelude/Header/Category/Thms.lean)
have one point, with every allowed image for preservation or no images
for reflection. Reflection keeps the function direction.

## Reproduce the shared object check

From the repository root with the pinned Lean toolchain, Docker, Python 3,
jq and sha256sum, use a new producer directory.

```sh
lake build --wfail Silmaril.Elf.CAbi.Header.Category.Examples Silmaril.Elf.CAbi.Header.Category.Axioms
lake env leanchecker --fresh Silmaril.Elf.CAbi.Header.Category.Examples
bash tools/hdd-sqlite/build.sh /tmp/sqlite-elf-pilot
bash tests/tools/lean-hdd/sqlite-blob.sh /tmp/sqlite-elf-pilot/libsqlite3.so --elf-header
```

The [Linux amd64 producer](../../../tools/hdd-sqlite/build.sh) and
[manifest](../../../tools/hdd-sqlite/pilot.elf.json) pin the input and
output. The file is 1,208,128 bytes with SHA-256
`1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660`.
The runner checks the digest, regenerates the store, compiles
[SqliteBlob](../../../tests/tools/lean-hdd/SqliteBlob.lean) and imports
its `elfBlob`, `soleImage` and `elfBlob_length` into the
[header consumer](../../../tests/tools/lean-hdd/SqliteElfHeader.lean).
The consumer proves the local slice equality, checks both existing readers,
and bundles `MainHeader` in `Specific.ValidSysV`. The runner prints
assumptions and replays the fixture with `leanchecker --fresh`.

The producer, hash check and reading file bytes into Lean literals are
external trust boundaries. Kernel proofs concern those literals and their
agreement with the generated store. Linux provenance comes from the build
recipe. Only the main header and its offset/count fields are studied.
