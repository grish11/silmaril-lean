# Blob images of complete documents

Import [`Silmaril.Formats.Blob.Thms`](Thms.lean). See the
[checked examples](Examples.lean) and the [prelude image model](../../../docs/projects/formats/value-images.md).
Build with the repository's `lean-toolchain` and `lake-manifest.json`.

```sh
lake build --wfail +Silmaril.Formats.Blob.Examples
```

## Choosing an interpretation

In `Silmaril.Blob`, each trait below specializes the proposition class
`IsFormat R s v`. A witness consists of a blob `b` in the image of `s`,
an AST `a` in the image of `v`, and a proof of `R a b`. The two carriers
can be unrelated types. An empty image on either side makes the trait false.
Erased blobs work directly. No executable byte provider is required.

| Trait | AST image of `v` | Byte relation | Carrier with this Blob image |
|---|---|---|---|
| `IsRFCJSON` | `JSONAst` | `rfcJSON` | Plain AST |
| `IsRFCJSONL` | `List JSONAst` | `rfcJSONL` | `⟨asts⟩ : JSONLines` |
| `IsCBOR` | `CBORAst` | `cbor` | Plain AST |
| `IsDRISL` | `CBORAst` | `drisl` | `⟨ast⟩ : DRISL` |
| `IsATProtoDRISL` | `CBORAst` | `atProtoDRISL` | `⟨ast⟩ : ATProtoDRISL` |

Plain ASTs, including lists on the value side of JSONL, have identity AST images.
`Format.View R` selects a relation as the Blob image of a wrapped AST.
`printedJSON.pack a` instead selects the existing structural printer as a
total lossless codec. It makes no JCS claim. Profile views have a partial
evaluator (`BlobLike?`) that returns `none` for invalid trees. No serializer
is installed on SQL values or on lists in general.

## Working with witnesses

The [format-independent API](Relation/Thms.lean) depends only on the prelude.

* `IsFormat.of_images` builds a trait. `h.witness` extracts the two images
  and the relation. `iff_source`, `iff_value`, `iff_at` and `iff_canon`
  eliminate one or both existential choices when the images are singletons.
* `congr` transports along pointwise equality of image sets. `ast_eq`
  identifies canonical ASTs read from a common singleton source. Every
  format here is unambiguous in this direction.
* For a deterministic format, `toBlob_eq_of_common` compares encodings
  of the **same AST**. For two trait proofs with the same value carrier,
  `toBlob_eq` and `imageEq` require `IsAtom A v` and `BlobLike` sources.
  `eq_of_injective` then identifies source states when their projection
  is injective. Two proofs about a multivalued carrier may select different
  ASTs. The examples exhibit such a pair even for DRISL.

## Syntax, equality and limits

The `exists_*_iff` theorems characterize coverage of the existing byte
languages. All require complete input. A prefix of a valid JSON document
can itself be valid, as with `0` and `0 `. For CBOR,
[`Item.prefix_unique`](../Cbor/Interpret/Thms.lean) proves that two complete
first items in the same stream have equal bytes and equal remaining suffixes.

* [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259) uses the
  [ordered reader](../JsonWire/Thms.lean), proved equivalent in acceptance
  to the UTF-8 RFC byte grammar. Surrounding JSON whitespace is allowed.
  A BOM, comments, trailing commas and a second value are rejected.
  Strings and names are UTF-16 units, including lone surrogate escapes.
  Objects retain order and duplicate names. Decimal sign, coefficient and
  exponent are exact, including signed zero. Structural equality can
  distinguish mathematically equal numbers. Spelling and whitespace are
  absent from the AST. `rfcJSON_alternatives` exhibits two texts for zero.
* [JSON Lines](https://jsonlines.org/) uses [`.jsonLines`](../JsonLines/Defs.lean).
  Each LF-free line is a whole RFC text. CR is JSON whitespace, so CRLF
  works. A final LF is optional. Empty input denotes the empty list.
  Blank and whitespace-only lines fail. An escaped `\n` stays inside a
  string. A literal LF separates lines. UTF-8 is required throughout.
* [RFC 8949](https://www.rfc-editor.org/rfc/rfc8949) uses **well-formedness**
  (§3). [`Cbor.HasValue`](../Cbor/Interpret/Defs.lean) interprets the
  complete event stream, concatenating indefinite string chunks and
  preserving array and map order, duplicate keys, raw text bytes, tags,
  float width and bits. Every syntactic item has exactly one such value.
  UTF-8 validity, generic key equivalence and tag-specific validity (§5)
  are outside this relation. `cbor_alternatives` exhibits `00` and
  `18 00` for unsigned zero.
* [DRISL](https://dasl.ing/drisl.html) and the
  [ATProto data model](https://atproto.com/specs/data-model) use
  [`.drislExactCid` and `.atprotoCoreExactCid`](../Cbor/Drisl/Defs.lean).
  These require shortest heads, definite lengths, valid UTF-8, strictly
  sorted distinct text keys and the DASL tag-42 link rule with exact CID
  consumption. DRISL permits finite binary64 except negative zero.
  ATProto core excludes floats and restricts integers to signed 64 bits.
  The exact CID boundary is a profile choice. Lexicon validation, reserved
  field rules and record-specific constraints are outside the core profile.
  Neither name is an alias for DAG-CBOR.

`profiled` intersects the CBOR interpretation with profile membership
**on the original bytes**. The language witness may initially name a different
tree. The event roundtrip and uniqueness of interpretation identify the two
trees, yielding `profiled_iff`. Thus `isDRISL_existsUnique_iff` and
`isATProtoDRISL_existsUnique_iff` give exactly one blob precisely for valid
ASTs. `isProfiled_iff_check` factors out the existing complete profile
checker when the source has a singleton byte image.
