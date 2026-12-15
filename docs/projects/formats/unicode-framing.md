# Unicode scalar and string byte images

Import [`Silmaril.Prelude.Unicode.Thms`](../../../Silmaril/Prelude/Unicode/Thms.lean)
for executable bytes, lengths and [framing](byte-framing.md). The unit of text
is one Unicode scalar value. The widths below count bytes.

| Scalar | String | Encoding | Bytes per scalar | List image |
| --- | --- | --- | --- | --- |
| `Char` | — | Scalar value as UInt32 LE | 4 | Fixed-width packed image |
| `UTF8` | `String` | UTF-8 | 1–3 in the BMP, 4 above U+FFFF | Unique boundaries |
| `UTF16LE` | `UTF16LEString` | UTF-16LE | 2 or 4 | Unique boundaries |
| `UTF16BE` | `UTF16BEString` | UTF-16BE | 2 or 4 | Unique boundaries |
| `UTF32LE` | `UTF32LEString` | UTF-32LE | 4 | Fixed-width packed image |
| `UTF32BE` | `UTF32BEString` | UTF-32BE | 4 | Fixed-width packed image |

Lean `Char` follows the [Rust scalar domain](https://doc.rust-lang.org/std/primitive.char.html)
with an explicit little-endian byte order. C `char` is a separate byte-sized type.
See [fixed-width niches](fixed-width-niches.md) for the checked scalar decoder.
`UTF32.char_list_image_iff` relates the packed list to strict UTF-32LE decoding.
For example, `bytes ['A']` has four bytes and `bytes "A"` has one.
To preserve a UTF-8 wire format, use `bytes (UTF8.mk c)` for one scalar
and `bytes (cs.map UTF8.mk)` for a list.

The wrapper names are in `Silmaril.Blob`. `UTF16LE` and `UTF32LE` are
aliases for the original `UTF16` and `UTF32`. Wrapped strings store
the original `String` in `.text`. Their bytes agree with the list of
wrapped characters in `.scalars`. All strings have a dynamic byte length,
including UTF-32, where it is four times the number of scalars.

NUL and U+FEFF are data. No byte-order mark is inserted, stripped or
used to switch encodings. Byte order applies within each code unit.
For a supplementary scalar `v`, UTF-16 writes
the high unit `0xD800 + (v - 0x10000) / 1024` followed by the low unit
`0xDC00 + (v - 0x10000) % 1024`. See
[Unicode, Chapter 3, §§3.9–3.10](https://www.unicode.org/versions/Unicode16.0.0/core-spec/chapter-3/).

```lean
import Silmaril.Prelude.Unicode.Thms
open Silmaril Silmaril.Blob

example (cs : List Char) : bytes (cs.map UTF8.mk) = (String.ofList cs).toUTF8 :=
  utf8_bytes_eq cs

example (s : String) (h : s ≠ "") : ∃ n, UniquePrefix UTF8 s n :=
  utf8_prefix s h

example (s : String) : ByteArray × ByteArray :=
  (bytes (UTF16LEString.mk s), bytes (UTF16BEString.mk s))

example (s : UTF32BEString) : byteLength s = s.text.length * 4 :=
  EncodedString.length_fixed s

example (s : UTF16BEString) (h : s.text ≠ "") : ∃ n, UniquePrefix UTF16BE s n :=
  EncodedString.prefix s h

example (s t : String) : ((s * t : String) : Blob) = (s : Blob) * (t : Blob) :=
  coe_mul s t

example (s t : UTF32BEString) : ((s ++ t : UTF32BEString) : Blob) = (s : Blob) ++ (t : Blob) :=
  coe_append s t

example : ((∅ : UTF16LEString) : Blob) = Blob.empty := coe_empty
```

Each carrier uses the core `Bytes` provider to derive `BlobLike` and the
coercion to `Blob`. All five string encodings preserve `++`, `*`, `∅`
and `1` under that coercion. Multiplication concatenates text and the
identity is empty text. On plain `String`, use `open scoped Silmaril.Blob`
for the extra notation. These scoped operations agree by reduction with
the [TextDecoder string monoid](../../../Silmaril/Formats/TextDecoder/String/Defs.lean).
The prelude needs no Mathlib imports.

Each element type has `UniquePrefixes`. On an arbitrary input this promises
a unique length **if** a scalar prefix exists. On nonempty encoded text
`utf8_prefix` and `EncodedString.prefix` prove existence.
Empty text encodes the empty list and has no scalar prefix. A valid first
scalar can precede malformed bytes, which prevent a whole-list image.

`utf8_validPrefix_iff` relates a boundary to Lean's `ByteArray.utf8DecodeChar?`.
`utf8_list_image_iff` relates exact list images to `String.ofList`.
The [Formats header](../../../Silmaril/Formats/Unicode/Framing/Thms.lean)
proves agreement with the independent [UTF-16](../../../Silmaril/Formats/Unicode/UTF16/Defs.lean)
and [UTF-32](../../../Silmaril/Formats/Unicode/UTF32/Defs.lean) specifications.
In each of the `UTF16`, `UTF16BE`, `UTF32` and `UTF32BE` namespaces,
`scalar_image_iff`, `list_image_iff` and `string_image_iff` characterize
images by strict decoding of the entire input. These are encoding-specific proofs. Prefix freedom
alone determines only a boundary.

## Checks

The [prelude tests](../../../Silmaril/Prelude/Unicode/Examples.lean) exercise
the executable providers and boundary laws. The
[Formats tests](../../../Silmaril/Formats/Unicode/Framing/Examples.lean)
check malformed representations and audit the agreement theorems.
Run with the [pinned toolchain](../../../lean-toolchain).

```sh
lake --wfail build +Silmaril.Prelude.Unicode.Examples +Silmaril.Prelude.Image.Axioms \
  +Silmaril.Formats.Unicode.Framing.Examples
lake env leanchecker Silmaril.Prelude.Unicode Silmaril.Proofs.Prelude.Unicode
for mod in Silmaril.Formats.Unicode.Framing.Thms Silmaril.Formats.Unicode.Framing.Examples \
    Silmaril.Proofs.Formats.Unicode.Framing.Agreement; do
  LEAN_NUM_THREADS=1 lake env leanchecker "$mod" || exit 1
done
```
