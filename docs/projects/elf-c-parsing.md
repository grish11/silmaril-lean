# ELF C ABI parsing foundation

This tutorial introduces the shared fixed-width reader used by later ELF C ABI
layouts. It deliberately stops at byte framing. It does not define an ELF header,
program-header entry, section entry, symbol, or relocation record.

The public Lean entry points are

* [`Silmaril.Elf.CAbi.Parsing.Defs`](../../Silmaril/Elf/CAbi/Parsing/Defs.lean)
  for the decoder and its source adapters.
* [`Silmaril.Elf.CAbi.Parsing.Thms`](../../Silmaril/Elf/CAbi/Parsing/Thms.lean)
  for exact-width and memory-consumption laws.
* [`Silmaril.Elf.CAbi.Parsing.Tests`](../../Silmaril/Elf/CAbi/Parsing/Tests.lean)
  for kernel-reduced toy examples.

Build the foundation and examples with

```sh
lake build --wfail Silmaril.Elf.CAbi.Parsing.Defs \
  Silmaril.Elf.CAbi.Parsing.Thms \
  Silmaril.Elf.CAbi.Parsing.Tests
```

The source of truth for ELF field declarations, widths, and ordering is the ELF
generic ABI. This foundation does not choose a concrete ELF profile. Later profile
code can preserve identification bytes as raw fields and reject them when a profile
requires ELF64 little-endian.

## The fixed-width contract

`Decoder α` contains a natural `width` and a total function
`ByteVec width → Option α`. A decoder therefore performs two independent steps.

1. An adapter establishes the exact byte width or a prefix boundary.
2. `decode` either returns a value or reports `Error.invalid` through `apply`.

The four exact adapters accept the repository's four byte forms.

* `exactList` accepts `List UInt8`.
* `exactByteArray` accepts `ByteArray`.
* `exactPacked` accepts `PackedBytes`.
* `exactVec` accepts `ByteVec n`.

Exact adapters return `Error.tooShort`, `Error.tooLong`, or `Error.invalid`.
This keeps input extent separate from profile validation. `ByteVec` and
`PackedBytes` adapters use dependent width casts and slices, so their successful
paths do not first copy through a list.

The prefix adapters are `decodePrefixList`, `decodePrefixByteArray`,
`decodePrefixPacked`, and `decodePrefixVec`. Each consumes exactly `width` bytes
and returns the decoder value with the true remainder. A short prefix returns
`Error.tooShort`. A profile rejection returns `Error.invalid` after the boundary
has been established.

For a profile-specific validation layer, choose the result type `α` as a validated
subtype. For example, a later C ABI profile may use
`{ value : UInt64 // Profile value }`. The framing adapter remains generic and a
failed profile proof remains `Error.invalid`. This prevents too-short data, extra
data, and a rejected value from being represented by one sentinel.

## Memory reads

`readMemory` reads from the existing `Silmaril.Process.Memory` model with its
`.read` permission and non-wrapping bounded span check. A failed permission,
missing backing byte, address-bound failure, or other unavailable span returns
`Error.memoryUnavailable`. A successful result is `(value, width)`, and
`readMemory_consumes` proves that the reported consumed size is exactly the
decoder width.

`Process.Memory` models a finite byte map plus region permissions. Its `readBytes`
operation checks the complete span before reading backing bytes. The zero-length
case still follows that model's address rule. The C ABI adapter does not replace
those bounds with a fabricated default byte.

## A toy fixed-width layout

The tests use a private two-byte unsigned little-endian decoder. The byte sequence
`34 12 AA` decodes to `0x1234` with `AA` as the remainder. The same result is
checked through a list, byte array, packed bytes, and a dependent byte vector.
The memory example maps three readable bytes and checks an unavailable two-byte
read beginning at address two. This is a reader exercise only. It is not an ELF
record model.

The byte order follows the existing `ByteVec` convention. Byte zero is the least
significant byte. For ELF, the generic ABI defines the ELF identification class and
data encoding, the ELF64 structures define the member widths and order, and the
ABI leaves profile-dependent interpretation such as machine and OS ABI to later
layers.

References

* [ELF object file format, `elf(5)`](https://man7.org/linux/man-pages/man5/elf.5.html)
* [System V ABI, ELF header](https://gabi.xinuos.com/elf/02-eheader.html)
* [System V ABI, AMD64 supplement](https://gitlab.com/x86-psABIs/x86-64-ABI/-/raw/master/x86-64-ABI/abi.pdf)
* [ISO C17 draft N2176, object representations and integer types](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2176.pdf)
