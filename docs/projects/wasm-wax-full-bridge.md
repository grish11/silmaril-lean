# Wax full lowering, T7: bridge to the certified Core module

Track T7 of [the Wax full lowering](wasm-wax-full-lowering.md) connects the Wax 0.3.0
target syntax (`Silmaril.Wasm.Wax.Full.Target`) to the repository's Core 3.0 + SIMD
module, `Silmaril.Wasm.Module`. That module is the one the certified tools work on:

- the encoder `Binaryen.Exe.encodeModule?`, sound by `encodeModule?_sound`;
- the decoder `Binary.Core.decode?`, sound by `decode?_sound`;
- the validator `Validation.validate?`, sound by `validate_sound`;
- the printer `Tools.Print.printModule`, whose text is checked by read-back.

The bridge is a pair of executable conversions with a proved inverse law. It does not
replace either side with a private representation. It adds no codec or validator: it
calls the ones above.

Reference: [ocsigen/wax](https://github.com/ocsigen/wax) at
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`), announced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides).

## Modules

All modules are under `Silmaril/Wasm/Wax/Full/Compile/Bridge/`. Proofs are under
`Silmaril/Proofs/Wasm/Wax/Full/Compile/Bridge/`.

| Module | Contents |
| --- | --- |
| `Instr.Defs` | `toTarget…` (Core → target) and `toCore…` (target → Core) for types, immediates, operator tables and instructions; `NonRep`, the reason a construct does not cross |
| `Instr.Thms` | `toCoreInstr t = .ok i ↔ toTargetInstr i = .ok t`, and the same law for sequences, value, heap and recursive types, limits, `memarg` and `v128` immediates |
| `Opcode.Thms` | The projection is defined exactly where the Wax encoder has an opcode, and returns the instruction the Core opcode tables (`Binary.Core.Opcodes`, transcribed from SpecTec) assign to that opcode |
| `Module.Defs` | `Layout`; `toTargetModule : Wasm.Module → Layout → Res Target.Module`; `toCoreModule : Target.Module → Res (Wasm.Module × Layout)`; `toTarget m` (the plain layout) |
| `Module.Thms` | `toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t`, and its corollaries (both round trips, injectivity) |
| `Validate.Thms` | `validateCore?`: the certified validator on a target module's Core projection. Sound (`validateCore?_sound`); on an embedded module it equals `validate?` |
| `Codec.Defs` | Byte-level entry points: `encodeCore`, `decodeTarget` (for the decompiler), `encodeChecked` (written by the Wax writer, read back by the certified decoder); `moduleEq` |
| `Tests` | Run against `Binaryen.Exe`, the Core decoders, the validator and `Tools.Print` (below) |

## The correspondence

A target module records more than Core syntax does. `Layout` carries all of it, so the
bridge loses nothing:

| Target module | Layout field |
| --- | --- |
| Import groups (compact import section): `group1`, `group2` with module name, shared description and length | `imports : List ImportShape` |
| A table written without an initializer (the Core table then has the implicit `ref.null` of its element type, as the binary format and decoder read it) | `tableInit : List Bool` |
| `metadata.code.compilation_priority` per function | `priorities` |
| The `name` section | `names` |
| `target_features` | `targetFeatures` |

`Layout.plain m` has single imports, writes a table initializer only when it is not the
default, and has no metadata. This is how `Binaryen.Exe` writes modules.

Other representation differences, each handled exactly:

- **Functions.** A Core function holds its type and body together. The target splits
  them into the function and code sections. Sections of different lengths are rejected.
- **Indices and bounded values.** Core uses `Fin (2^32)`, `Fin (2^64)` and lane bytes; the
  target uses `Nat`. A target value out of range is rejected.
- **Alignment.** Core stores the exponent, the target the byte count `2^a`. Both sides
  require `a < 64`: bit 6 of the `memarg` alignment field flags a memory index.
- **`v128` immediates** are the 16 little-endian bytes the Core grammar reads.
- **Signedness, shapes and widths** follow the opcode (`Opcode.Thms`). For example,
  `i16x8.extend_high_i8x16_s` is Core `vecConvert (int i8x16) (int i16x8) (extend high
  signed)`, and `f64x2.convert_low_i32x4_u` is `vecConvert (int i32x4) (float f64x2)
  (convert (some low) unsigned)`.
- **Constants** keep their bit patterns. Target `memory.init`/`table.init` keep text
  order, as Core does.

### What does not cross

Each class fails with a `NonRep` naming the construct.

| Class | Cases |
| --- | --- |
| `feature` | Stack switching (`cont.*`, `resume*`, `suspend`, `switch`, `cont`/`nocont` heap types, `cont` composite types); wide arithmetic; threads (atomics, `atomic.fence`, shared limits); custom descriptors (exact heap types, `descriptor`/`describes`, the `*_desc` instructions, exact function imports); custom page sizes; legacy `try`/`catch` |
| `hint` | `hinted` instructions (branch, frequency and call-target hints). Core syntax has no place for them; a later increment carries them in `Layout` |
| `noOpcode` | Syntax either side can spell that names no instruction: `i32.extend32_s`, a 64-bit pack size, `i32.load32_*`, `i8x16.mul`, `i64x2.lt_u`, `i64x2.min_*`, `f32x4.all_true`, a mismatched `extract_lane` sign, wrong `extmul`/`narrow`/`convert` shapes, … Rejected on both sides, so the bridge is a bijection between real instructions |
| `range`, `alignment` | Out-of-range target values; alignments that are not `2^a` with `a < 64` (on either side) |
| `annotation` | A filled parameter, field or type name in the target type syntax. The binary instance leaves these empty; names travel in `Layout.names` |
| `supertypes` | A Core subtype with more than one supertype (the binary format has at most one) |
| `layout` | A declarative data segment; function and code sections of different lengths; a layout that does not match the module |

## Evidence

Built with:

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Bridge.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Bridge.Opcode.Thms
```

The test module builds every other bridge module. Its `#guard`s check:

1. **Byte agreement with the certified encoder.** Two modules: a valid one in the
   Binaryen profile, and one exercising GC types, recursion groups with subtyping, typed
   references, `try_table`, tags, SIMD and relaxed SIMD, 64-bit memories and tables, and
   every element and data mode. For both, `encodeCore` (the Wax writer) produces exactly
   the bytes of `Binaryen.Exe.encodeModule?`, and the certified decoder reads them back as
   the original module.
2. **Decompiler round trip.** `decodeTarget`, then `encodeChecked`, reproduces the input
   bytes.
3. **Layout round trip.** A target module with names, compact import groups (`group1` and
   `group2`), a written default table initializer, priorities and `target_features`:
   - its projection and layout rebuild a module whose writer bytes are equal;
   - the compact-import Core decoder reads those bytes as the projection.
4. **Validator.** `validateCore?` accepts the valid modules and rejects an ill-typed body.
5. **Text.** `Tools.Print.printModule` prints the Wax writer's bytes with a certified
   read-back.
6. **Instructions.** 71 target instructions, covering every operator family, cross to
   Core and back with the same Wax encoding.
7. **Rejections.** One check for each `NonRep` class, at instruction and module level.

The proofs use only `propext`, `Classical.choice` and `Quot.sound`. They contain no
`sorry`, no `native_decide` and no new axiom.

## Next increments

- A domain predicate on target modules, defined independently of the projection, proved
  equivalent to `(toCoreModule t).isOk`.
- Hints (`hinted`) carried in `Layout`, keyed by instruction position.
- A byte-level theorem on the common subset: the Wax writer's output for
  `toTargetModule m (Layout.plain m)` satisfies `Binary.Core.Encodes … m`, the relation
  `encodeModule?_sound` establishes for `Binaryen.Exe`. Today this agreement is checked
  by the tests above.
