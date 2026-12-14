# Pure finite-lane operations

[Definitions](../../../../Silmaril/Numeric/Vec/Defs.lean) use Lean core.
`Silmaril.Numeric.Vec α n` abbreviates `Fin n → α`. It fits Mathlib's
[tuple notation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/VecNotation.html)
and the lane functions of [Packed](x86-datatype.md). Lean's array-backed
`Vector` can supply such a function via `get`. An element can itself be a
tuple, a [binary encoding](floating-point.md), or an
[approximation ball](approximation-balls.md). Numeric contracts stay with
the scalar operations.

- `broadcast`, `map`, `mapIdx`, `zipWith` and `zipWith3` construct lanes.
  A type-changing map is a conversion. `All P x` specifies `P i (x i)`
  for every index. A Boolean lane predicate can supply a `Mask` for `select`.
- `gather p x` reads lane `p i` at output `i`. Use a bijection for a
  permutation or an injection for a subvector. `shuffle` accepts a tagged
  source index. Neither operation wraps an out-of-range index.
- `reduce step seed` folds left in increasing index order. `reduce_split`
  carries the exact prefix accumulator into the suffix, even for an
  order-sensitive step. An empty reduction returns the seed.

## Groups and fixed-width integers

[Vec.Group.Defs](../../../../Silmaril/Numeric/Vec/Group/Defs.lean) imports
Mathlib's `finProdFinEquiv`. For `g` groups of `k` sublanes, `group x i j`
reads lane `j + k * i`. `flatten` is its two-sided inverse, including
empty dimensions. `reduce_group_gather` gives the scalar fold when the
sublane map depends on the source group.

[Vec.Word.Defs](../../../../Silmaril/Numeric/Vec/Word/Defs.lean) uses Lean's
`BitVec` arithmetic modulo 2^w for width w. `ult` and `slt`
produce unsigned and signed comparison masks. `resizeUnsigned` preserves
the natural number on widening, `resizeSigned` the two's-complement
integer. Both retain the low bits on narrowing. Widening followed by
narrowing to the original width is lossless. For unbounded integers
use `zipWith` on `Vec Int n`.

Each topic's `Thms` import supplies the laws and extends `devectorize`.
The [combined examples](../../../../Silmaril/Numeric/Vec/Group/Examples.lean)
check wraparound, both sign interpretations, and permutations followed
by order-sensitive horizontal reductions.

```sh
lake build --wfail +Silmaril.Numeric.Vec.Group.Examples
lake env leanchecker --fresh Silmaril.Numeric.Vec.Group.Examples
```

### Standard Wasm SIMD and XMM integer addition and subtraction

For every pair of 128-bit inputs, the following standard Wasm operations
return exactly the packed XMM result. Each row denotes lane-local arithmetic.
The [floating-point comparison](intervals.md#standard-wasm-simd-addition)
needs a rounding mode and lane hypotheses. These integer results hold on all
bit patterns, independently of the Wasm execution profile.

| Wasm shapes | Operations | Named SSE operations | Lane result at width w |
| --- | --- | --- | --- |
| `i8x16`, `i16x8`, `i32x4`, `i64x2` | `add`, `sub` | `PADDB/W/D/Q`, `PSUBB/W/D/Q` | Low w bits of the sum or difference |
| `i8x16`, `i16x8` | `add_sat_s`, `sub_sat_s` | `PADDSB/W`, `PSUBSB/W` | Interpret both inputs as signed and clamp to [−2^(w−1), 2^(w−1)−1] |
| `i8x16`, `i16x8` | `add_sat_u`, `sub_sat_u` | `PADDUSB/W`, `PSUBUSB/W` | Interpret both inputs as unsigned and clamp to [0, 2^w−1] |

The [Wasm-only header](../../../../Silmaril/Wasm/Execution/VecInt/Thms.lean)
relates `ivbinop` to `Vec.zipWith`. Modular operations use `Vec.Word.add`
and `sub`. Saturation uses the existing [Wasm scalar
helpers](../../../../Silmaril/Wasm/Numerics/Vector.lean).
Lane i starts at bit i·w. `VecInt.input_pack` and `simp only [devectorize]`
recover the corresponding scalar expression, with no carry or borrow between lanes.

The optional [XMM header](../../../../Silmaril/X86/Intrinsics/WasmInt/Thms.lean)
uses a [table of 16 matches](../../../../Silmaril/X86/Intrinsics/WasmInt/Defs.lean).
For example, `WasmInt.Match.psubusw.valid` checks the Wasm shape.
Its `canonical` and `canonical_sse` theorems give `some` of the complete
[all-active intrinsic](../../../../Silmaril/X86/Intrinsics/Words/Defs.lean)
and [named SSE](../../../../Silmaril/X86/Features/Ext/SsePacked/Semantics.lean)
results, respectively. `profile` gives the named result for `vecIntBinOp`.
The [proof](../../../../Silmaril/Proofs/X86/Intrinsics/WasmInt/Basic.lean)
aligns the lane layouts and both clamp implementations. Subtraction uses
the old SSE destination minus the source. The observation is the low 128
result bits of functional models. It excludes masked writes, other register
state, memory, decoding, compiler lowering and hardware conformance.
For intrinsic expressions with a write mask,
[`VecBridge.words_select`](../../../../Silmaril/X86/Intrinsics/VecBridge/Thms.lean)
retains the merge or zero fallback. Neither the Wasm-only header nor portable
`Vec` imports x86.

[Checked examples](../../../../Silmaril/X86/Intrinsics/WasmInt/Examples.lean)
separate the three byte sums, exercise both lower clamps on word subtraction,
and locate the high lane after a low-lane borrow.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.WasmInt.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.WasmInt.Examples
```

#### Where the lane proof can be reused

* Low products such as `i16x8.mul` and `PMULLW`, and rounded unsigned averages
  on bytes and words, are candidates for the same proof. High products, widening
  products and pairwise sums require separate width, signedness and index proofs.
* Widening selects a half and a sign or zero extension. Wasm narrowing reads
  **signed** source lanes even for an unsigned destination, clamps and joins
  two inputs. Portable low-bit truncation alone cannot implement it.
* Comparisons require matching signedness and predicate. Wasm produces
  all-ones or zero lanes. A Boolean `Vec.Mask` or x86 k-register result needs
  an explicit encoding, distinct from a write mask.
* Wasm broadcasts one i32 count modulo w. Ordinary x86 packed shifts clamp
  large counts, producing zero on logical shifts and sign fill on arithmetic
  right shifts. At count w, Wasm preserves each lane. Normalize the count
  before comparing and account for uniform versus individual x86 lane counts.
* Two-source Wasm shuffles index the concatenated inputs. Standard byte
  swizzle zeros every index ≥16. [XMM PSHUFB](../../../../Silmaril/X86/Intrinsics/Permute/Thms.lean)
  zeros a high-bit control and otherwise reads the low four index bits.
  Control 16 thus selects byte zero on XMM. A proof must align source order,
  bounds and zeroing.

## Scalarization

Import [Thms](../../../../Silmaril/Numeric/Vec/Thms.lean) for `Vec.ext`
and `simp only [devectorize]`. The named set rewrites projections and
exposes the scalar fold. Fusion preserves the scalar expression tree,
including all intermediate rounding. Selection specifies the result at
each lane. There is no evaluation-order, dispatch or timing contract.

[Examples](../../../../Silmaril/Numeric/Vec/Examples.lean) check a masked
permutation followed by a horizontal reduction, an empty input and a
shuffle with repeated indices.

```sh
lake build --wfail +Silmaril.Numeric.Vec.Examples
lake env leanchecker --fresh Silmaril.Numeric.Vec.Examples
```

## Packed storage

[X86.Datatype.Vec.Defs](../../../../Silmaril/X86/Datatype/Vec/Defs.lean)
adapts a [Packed](x86-datatype.md) witness without importing a machine
model. For a positive lane width dividing the register width exactly,
`p.unpackVec decode image` reads every slot, starting at the low bits.
`p.packVec encode lanes` fills every slot. Pass `id` for raw `BitVec`
lanes or the catalog's `Scalar.ofBits` and `Scalar.toBits` for typed
storage. These codecs preserve all encodings, including NaN payloads.

[Thms](../../../../Silmaril/X86/Datatype/Vec/Thms.lean) proves each
round trip under the corresponding scalar inverse law.
`p.writeVec encode mask old lanes` preserves every inactive slice of
`old` without an inverse hypothesis. Include the layout's active-slot
bound in the mask when only a prefix may be written. This adapter
does not validate the image or assign an instruction's write policy.

```sh
lake build --wfail +Silmaril.X86.Datatype.Vec.Examples
lake env leanchecker --fresh Silmaril.X86.Datatype.Vec.Examples
```

## IEEE results

Import [Vec.IEEE.Defs](../../../../Silmaril/Numeric/Vec/IEEE/Defs.lean)
for `Vec.IEEE.add`, `sub`, `mul` and `div`. Each takes an explicit
`Ieee754.RoundingMode` and two tuples of `Ieee754.Binary F` (including
`Binary32` and `Binary64`). Each lane returns the scalar `Ieee754.Result`,
with the encoding and all five flags. The [scalar contract](floating-point.md)
includes gradual underflow, tininess after rounding and canonical arithmetic
NaNs. `values` and `flags` project the two tuples. Retain both if the next
operation uses the values and the earlier exceptions are observable.

`masked mask results passthrough` selects the entire active result or the
unchanged inactive value with empty flags. It promises no suppression of
evaluation. For an inactive lane that should retain *previous* flags, use
`Vec.select` with two result tuples. No flags are combined across lanes or
steps. A caller can request an explicit `reduce Flags.union Flags.empty`.

[IEEE.Thms](../../../../Silmaril/Numeric/Vec/IEEE/Thms.lean) extends
`devectorize` and proves the scalar delivery specification for every lane.
[Examples](../../../../Silmaril/Numeric/Vec/IEEE/Examples.lean) test directed
rounding at a binary32 midpoint, binary64 division by zero and preservation
of an inactive signaling NaN payload.

```sh
lake build --wfail +Silmaril.Numeric.Vec.IEEE.Examples
lake env leanchecker --fresh Silmaril.Numeric.Vec.IEEE.Examples
```

The same imports supply `sqrt`, single-rounding `fma`, `convert`, `ofInt`
and `toInt`, each with projection and scalar specification theorems.
`convert` is a numeric operation with a destination format inferred from
the result type. It can canonicalize NaNs even when the formats agree.
`toInt` also requires an overflow policy, a destination range and a
Boolean controlling inexact signaling.

The examples distinguish FMA from two rounded operations, retain both
stages' flags, widen negative zero, narrow a subnormal midpoint and
exercise an out-of-range integer conversion. The rewrite set never
contracts a multiply followed by an add.
