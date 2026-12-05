# ELF C ABI parsing foundation and record adapters

This document describes the shared fixed-width byte reader and the additive
record adapter entrypoint connecting it to the shipped ELF64 C ABI record codecs.

The public Lean entry points are

* [`Silmaril.Elf.CAbi.Parsing.Defs`](../../Silmaril/Elf/CAbi/Parsing/Defs.lean)
  for the `Decoder` core, total/scalar/refinement/composition combinators, and
  multi-source adapters.
* [`Silmaril.Elf.CAbi.Parsing.Thms`](../../Silmaril/Elf/CAbi/Parsing/Thms.lean)
  for exact-width, prefix, totality, refinement, composition, and
  memory-consumption laws.
* [`Silmaril.Elf.CAbi.Parsing.Tests`](../../Silmaril/Elf/CAbi/Parsing/Tests.lean)
  for kernel-reduced core reader examples.
* [`Silmaril.Elf.CAbi.Adapters.Defs`](../../Silmaril/Elf/CAbi/Adapters/Defs.lean)
  for the concrete ELF64 C ABI record adapters (`elf64Sym`, `elf64Rel`,
  `elf64Rela`, `elf64Nhdr`) and the separate generic symbol profile
  (`GenericSymbolProfile`, `elf64SymGeneric`).
* [`Silmaril.Elf.CAbi.Adapters.Thms`](../../Silmaril/Elf/CAbi/Adapters/Thms.lean)
  for proved totality of the raw record decoders and agreement with
  `Silmaril.Elf.CAbi.Records`.
* [`Silmaril.Elf.CAbi.Adapters.Tests`](../../Silmaril/Elf/CAbi/Adapters/Tests.lean)
  for exact, prefix/suffix, `Process.Memory`, and malformed-profile examples.

Build the foundation, concrete record adapters, and tests with

```sh
lake build --wfail \
  +Silmaril.Elf.CAbi.Parsing.Defs \
  +Silmaril.Elf.CAbi.Parsing.Thms \
  +Silmaril.Elf.CAbi.Parsing.Tests \
  +Silmaril.Elf.CAbi.Adapters.Defs \
  +Silmaril.Elf.CAbi.Adapters.Thms \
  +Silmaril.Elf.CAbi.Adapters.Tests
```

The source of truth for ELF field declarations, widths, and ordering is the ELF
generic ABI. The generic parsing core does not choose a concrete ELF profile;
profile checks are layered separately on top of total raw decoders.

## The fixed-width contract

`Decoder α` contains a natural `width` and a total function
`ByteVec width → Option α`. A decoder therefore performs two independent steps.

1. A source adapter establishes the exact byte width or a prefix boundary.
2. `decode` either returns a value or reports `Error.invalid` through `apply`.

### Total construction, composition, and separate profile validation

Raw fixed-width structs should never fail once their width is established. The
combinator API separates total raw decoding from profile validation:

* **Total construction:** `Decoder.total width f`, `Decoder.bytes width`,
  `Decoder.natLE width`, and the zero-copy little-endian scalar decoders
  `Decoder.u8`, `Decoder.u16LE`, `Decoder.u32LE`, `Decoder.u64LE`, and
  `Decoder.i64LE`. `Decoder.IsTotal d` witnesses that `d.decode bytes` is always
  `some`, so `d` never produces `Error.invalid` on exact-width or sufficient-prefix
  inputs (`IsTotal.apply_ne_invalid`, `IsTotal.exactVec_isOk`,
  `IsTotal.exactByteArray_isOk`, `IsTotal.decodePrefixByteArray_isOk`, etc.).
* **Total mapping and sequential composition:** `Decoder.map`, `Decoder.pair`,
  and `Decoder.seqWith`. `pair` splits a `ByteVec (d₁.width + d₂.width)` with
  direct `ByteVec.slice` calls (no list copies), preserves `IsTotal`
  (`IsTotal.pair`), and obeys `pair_decode_join`.
* **Profile validation:** `Decoder.map?`, `Decoder.guard`, and `Decoder.refine`.
  `d.refine P` validates a decidable profile predicate `P : α → Prop` and returns
  `Decoder { value : α // P value }`. Because framing runs before `decode`,
  length errors (`Error.tooShort`, `Error.tooLong`) always take precedence over
  profile rejection (`Error.invalid`).

### Source adapters and zero-copy paths

The four exact adapters accept the repository's four byte forms:

* `exactList` accepts `List UInt8`.
* `exactByteArray` accepts `ByteArray`.
* `exactPacked` accepts `PackedBytes`.
* `exactVec` accepts `ByteVec n`.

Exact adapters return `Error.tooShort`, `Error.tooLong`, or `Error.invalid`.
`ByteVec` and `PackedBytes` adapters use dependent width casts (`ByteVec.castWidth`)
and slices (`ByteVec.slice`), so their paths never copy through a `List`.

The prefix adapters are `decodePrefixList`, `decodePrefixByteArray`,
`decodePrefixPacked`, and `decodePrefixVec`. Each consumes exactly `width` bytes
and returns the decoded value with the untouched remainder.

* `decodePrefixByteArray` checks `d.width ≤ input.size`, extracts only the
  `d.width`-byte prefix via `input.extract 0 d.width` for `ByteVec.ofByteArray`,
  and defers extracting the suffix `input.extract d.width input.size` until
  `d.decode` succeeds. It never converts the full `ByteArray` to a `List`.
* `decodePrefixByteArray_eq_decodePrefixList`, `decodePrefixVec_eq_decodePrefixList`,
  and `decodePrefixPacked_eq_decodePrefixList` prove agreement across sources
  while preserving observable error precedence.

## Memory reads

`readMemory` reads from `Silmaril.Process.Memory` with its `.read` permission
and non-wrapping bounded span check. A failed permission, missing backing byte,
or out-of-bounds span returns `Error.memoryUnavailable`. A successful result is
`(value, width)`, and `readMemory_consumes` proves that the reported consumed
size is exactly the decoder width.

## Concrete ELF64 C ABI record adapters

[`Silmaril.Elf.CAbi.Adapters.Defs`](../../Silmaril/Elf/CAbi/Adapters/Defs.lean)
connects all four shipped fixed-width records from
`Silmaril.Elf.CAbi.Records`:

* `elf64Sym` (`Elf64_Sym`, 24 bytes)
* `elf64Rel` (`Elf64_Rel`, 16 bytes)
* `elf64Rela` (`Elf64_Rela`, 24 bytes)
* `elf64Nhdr` (`Elf64_Nhdr`, 12 bytes)

### Bridge boundary

`Silmaril.Elf.CAbi.Records` decodes from `Silmaril.KBytes` using little-endian
bit shifts on packed leaves. Rather than duplicating the field layout decoders
directly over `ByteVec`, `Adapters.Defs` bridges `ByteVec n` to `KBytes` via
`toKBytes bytes := KBytes.leaf n bytes.toNat`. This keeps:

* **Zero logic duplication:** field offsets and integer conversions remain owned
  by `Silmaril.Elf.CAbi.Records`.
* **Zero list copies on `ByteVec`/`PackedBytes`:** `KBytes.leaf n bytes.toNat`
  wraps the `BitVec` natural payload in O(1).
* **Proved totality and agreement:** `elf64Sym_isTotal`, `elf64Rel_isTotal`,
  `elf64Rela_isTotal`, and `elf64Nhdr_isTotal` prove all four raw decoders are
  total on exact-width `ByteVec` inputs, and `elf64*_decode_eq_kbytes` prove
  agreement with `Silmaril.Elf.CAbi.Records.*.decode` on any well-formed `KBytes`
  holding the same bytes.

### Separate profile validation (`elf64SymGeneric`)

`GenericSymbolProfile` checks that `st_info` has a known generic ABI
`SymbolBinding` and `SymbolType`, `st_other` has a known `SymbolVisibility`, and
the reserved upper six bits of `st_other` are zero. `elf64SymGeneric` layers
this predicate on top of `elf64Sym` via `Decoder.refine`. Unknown or
processor-specific symbol bytes still decode under `elf64Sym` (preserving raw
bits) and are rejected with `Error.invalid` only by `elf64SymGeneric`.

## Notes for a future fixed-width C struct macro

No generalized macro is introduced here, but a future macro deriving fixed-width
C ABI codecs can directly reuse:

* The scalar total decoders (`Decoder.u8`, `u16LE`, `u32LE`, `u64LE`, `i64LE`)
  and `Decoder.bytes width` for raw byte arrays.
* `Decoder.pair` / `Decoder.seqWith` and `Decoder.map` for field sequencing
  without list copies, together with `IsTotal.pair` / `IsTotal.map` for automatic
  totality proofs and `pair_decode_join` for encode/decode roundtrip proofs.
* `Decoder.refine` for optional profile predicates separate from raw struct
  decoding.
* The `KBytes.leaf n bytes.toNat` bridge pattern whenever a struct already has a
  `KBytes` decoder that should not be duplicated.

References

* [ELF object file format, `elf(5)`](https://man7.org/linux/man-pages/man5/elf.5.html)
* [System V ABI, ELF header](https://gabi.xinuos.com/elf/02-eheader.html)
* [System V ABI, AMD64 supplement](https://gitlab.com/x86-psABIs/x86-64-ABI/-/raw/master/x86-64-ABI/abi.pdf)
* [ISO C17 draft N2176, object representations and integer types](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2176.pdf)
