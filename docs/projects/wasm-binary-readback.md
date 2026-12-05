# Wasm binary read-back

The executable Core 3.0 decoder `Binary.Core.decode?` is proved **sound**
([`DecodeSound.lean`](../../Silmaril/Wasm/Binary/Core/DecodeSound.lean)): what it returns is
encoded by its input in the specification's grammar `Binary.Core.Encodes`. This development
proves the converse, **completeness**, and the laws it gives the certified encoder
`Binaryen.Exe.encodeModule?`.

| Module | Contents |
| --- | --- |
| [`Readback/Defs`](../../Silmaril/Wasm/Binary/Core/Readback/Defs.lean) | `ReadsBack p bs a` (the reader `p` consumes exactly `bs` and returns `a`, whatever follows) and `Complete G p` (it does so for every pair of the production `G`) |
| [`Readback/Thms`](../../Silmaril/Wasm/Binary/Core/Readback/Thms.lean) | completeness of every reader (LEB128, vectors, names, all types, instructions, entries, sections) and of `decode?`; exactness and output agreement |
| [`Canonical/Defs`](../../Silmaril/Wasm/Binary/Core/Canonical/Defs.lean), [`Canonical/Thms`](../../Silmaril/Wasm/Binary/Core/Canonical/Thms.lean) | `canonical? = decode?` then `encodeModule?`; read-back of the encoder, injectivity, fixed points |
| [`Proofs/…/Readback`](../../Silmaril/Proofs/Wasm/Binary/Core/Readback) | the proofs: combinators and LEB128 (`Basic`), types (`Types`), instructions by induction on fuel (`Instructions`), entries, the section loop and modules (`Module`) |

## Statements

For every set of encoding forms `F` and every module within the decoder's locals limit
(`WithinLocalsLimit m`: every function has at most `Decode.maxLocals = 50000` locals):

```lean
theorem decode?_complete (h : Module F b.data.toList m) (hmax : WithinLocalsLimit m) :
    decode? b = some m
theorem decode?_eq_some_iff (hmax : WithinLocalsLimit m) :
    decode? b = some m ↔ Encodes b.data.toList m
theorem decode?_eq_some_iff' :
    decode? b = some m ↔ Encodes b.data.toList m ∧ WithinLocalsLimit m
theorem decode?_eq_none_iff :
    decode? b = none ↔ ∀ m, Encodes b.data.toList m → ¬ WithinLocalsLimit m
theorem decode?_eq_iff (h₁ : Encodes b₁.data.toList m₁) (h₂ : Encodes b₂.data.toList m₂)
    (hm₁ : WithinLocalsLimit m₁) (hm₂ : WithinLocalsLimit m₂) :
    decode? b₁ = decode? b₂ ↔ m₁ = m₂
theorem decode?_encodeModule? (h : encodeModule? m = .ok bs) (hmax : WithinLocalsLimit m) :
    decode? ⟨bs.toArray⟩ = some m
theorem canonical?_of_encodes (h : Encodes b.data.toList m) (hmax : WithinLocalsLimit m)
    (he : encodeModule? m = .ok bs) : canonical? b = some bs
theorem canonical?_idem (h : canonical? b = some bs) : canonical? ⟨bs.toArray⟩ = some bs
theorem canonical?_eq_iff (h₁ : canonical? b₁ = some c₁) (h₂ : canonical? b₂ = some c₂) :
    c₁ = c₂ ↔ decode? b₁ = decode? b₂
```

All of them depend only on `propext`, `Classical.choice` and `Quot.sound`.

### Which laws are which

- **Laws for admitted outputs** (soundness): `decode?_sound`, `encodeModule?_sound`. They
  constrain what a successful run returns and say nothing about when runs succeed.
- **Completeness** (this development): `decode?_complete` says which inputs the decoder
  admits — every grammar encoding within the locals limit. It is proved by running the
  decoder's readers on grammar derivations, not by comparing outputs.
- **Characterization of output agreement**: `decode?_eq_iff` states agreement of decoder
  outputs through the grammar. Two binaries decode alike exactly when they encode the same
  module. The erased fields are therefore exactly those that `Encodes` leaves out of
  `Wasm.Module`: custom sections (including the `name` section) and their positions,
  LEB128 widths, omitted or present-but-empty sections, bare or explicit (`0x4F`) final sub
  types, singleton or `0x4E` recursion groups, implicit or explicit default table
  initializers, the element segment kinds that denote the same segment, and the presence of
  the data count section (subject to the module rule's side conditions).

### Target restriction

`decode?_withinLocalsLimit` proves that every module the decoder returns is within the
limit. `decode?_eq_some_iff'` and `decode?_eq_none_iff` therefore state the decoder's domain
without hypotheses. The decoder rejects a function with more than `maxLocals` locals, the limit of
`wasm-tools` and V8. The binary format allows up to `2 ^ 32 - 1`. Every theorem above that
concludes that a decoder run succeeds carries `WithinLocalsLimit`. No other restriction is
needed: the decoder's count checks, fuel and section ordering accept every grammar
derivation.

### Canonicalization

`encodeModule?` writes one representative of each class: minimal LEB128, no custom
sections, empty sections omitted, single-member groups and final sub types without
supertypes written bare, default table initializers implicit, function-index element
segments compacted, and a data count section exactly when there are data segments.
`canonical?` maps a binary to that representative. It is a fixed point on encoder outputs
(`canonical?_canonical?`) and depends only on the encoded module (`canonical?_of_encodes`).

## Use for compiler outputs

A compiler whose binary output is `encodeModule? (lower s)` (for example the Wax development's
`toWasm`) inherits, for every source `s` whose lowered module is within the locals limit:

1. **Read-back.** `decode? (toWasm s) = some (lower s)`. Any consumer that decodes first,
   such as the `wasm-tools print` port, gets the lowered module back.
2. **Canonicity.** `toWasm s` is a fixed point of `canonical?`.
3. **Conformance by decoding.** For a reference binary `r` (for example the upstream compiler's
   output with its `name` section), `decode? r = some (lower s)` holds exactly when `r` encodes
   the lowered module (`decode?_eq_some_iff`). This check is exact. It does not depend on
   custom sections, LEB128 widths, section omission or the optional encoding forms, which a
   byte comparison of stripped binaries would.

For the Wax Core fragment these corollaries are proved in
[`Wax/Full/Theory/Codec/Thms`](../../Silmaril/Wasm/Wax/Full/Theory/Codec/Thms.lean):
`toWasm_decode?` (decoding returns the lowered module exactly within the locals limit, and fails
otherwise), `toWasm_canonical?` and `toWasm_conforms_iff`. They use only `toWasm_sound` and the
shape `toWasm = encodeLowered ∘ …`, so they hold with or without a validation gate before
encoding.

## Contract for subset embeddings

This section records the obligations that an embedding of a source fragment into a larger
language must meet before it is formalized. It introduces no categorical structure. Let a
fragment `S'` embed into `S` through `ι : S' → S`, with lowerings
`lower' : S' → Except ε Wasm.Module` and `lower : S → Except ε Wasm.Module`.

| Obligation | Statement | Kind |
| --- | --- | --- |
| Lowering agreement | `lower (ι s) = lower' s` | equation on modules |
| Output soundness | `toWasm s = .ok b → ∃ m, lower s = .ok m ∧ Encodes b.data.toList m` | law for admitted outputs |
| Read-back | `lower s = .ok m → WithinLocalsLimit m → toWasm s = .ok b → decode? b = some m` | follows from `decode?_encodeModule?` |
| Injectivity modulo lowering | `b₁ = b₂ ↔ lower s₁ = lower s₂` for successful `toWasm`s | follows from `encodeModule?_injective` |
| Admission | a predicate `Admitted s` on sources with `Admitted s ↔ ∃ b, toWasm s = .ok b` | completeness, stated on `S`, never through outputs |

Equivalence of targets is `Encodes`-equivalence (encoding the same module), not byte
equality and not equality of some tool's output. Where a fragment's lowering is not exactly
the larger language's lowering, state the normalization explicitly (`lower (ι s) = norm (lower' s)`,
with `norm` a function on `Wasm.Module`) rather than weakening the agreement to output
equality.

## Remaining

- **Printer completeness.** `Tools.Print.printModule` certifies its text at run time
  (`r.certified`). A theorem that the certification passes for every decoded module would remove
  that check. It needs completeness of the text parser on the printer's image. That is not
  proved here.
