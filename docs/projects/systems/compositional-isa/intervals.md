# Closed intervals with IEEE endpoints

[Definitions](../../../../Silmaril/Numeric/Interval/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Interval/Thms.lean) ·
[Executable checks](../../../../Silmaril/Numeric/Interval/Examples.lean) ·
[IEEE operations](floating-point.md)

`Silmaril.Numeric.Interval F` stores two `Ieee754.Binary F` encodings or
an explicit empty or invalid tag. `Interval32` and `Interval64` specialize
the same definitions. Use `Binary32.equivF32` and `Binary64.equivF64`
for lossless changes of endpoint carrier.

## Two interpretations

`ofBounds` checks numerical order. Any NaN makes the pair invalid.
Reversed bounds are empty. Either ordering of signed zeros is valid and
retains the original bits. `normalize` applies the same check to raw `cc`
pairs and preserves membership. Invalid and empty are distinct at the API
but both have no members.

`ContainsExt` uses the existing Approx ordered observations in Mathlib's
extended reals. `Contains` restricts them to real numbers, including
unrepresentable ones. With finite endpoints these sets agree under the
embedding (`finiteBounds_ext`). The singleton at positive infinity has
one extended member and no real member. `entire` includes both infinities.

## Directed delivery and balls

`round_lower` and `round_upper` derive one-sided bounds from the IEEE
`Std.RoundSpec` grid witnesses. They cover gradual underflow and saturation
or infinity on overflow, without a normal-range premise. `ofRat_mem` lifts
these bounds to every real between exact rational endpoints. `convert_mem`
preserves extended membership under `convert`, including `to32` and `to64`.
Order is checked before conversion. A rational zero is delivered as positive
zero. Converting an IEEE zero preserves its sign.

`ofBall` accepts stored Approx balls with exact rational views, including
binary32 and binary64 fields. It requires finite fields and a nonnegative
radius. `ofBall_mem` uses the successful read and encloses the whole real
ball. In the reverse direction, `toBall?` requires ordered finite endpoints.
`toBall_mem` gives equivalence for the exact rational midpoint and half-width
interpreted in the reals.

### Storage in a floating-point ball

[Conversion](../../../../Silmaril/Numeric/Interval/Storage/Defs.lean) ·
[Containment laws](../../../../Silmaril/Numeric/Interval/Storage/Thms.lean) ·
[Checks](../../../../Silmaril/Numeric/Interval/Storage/Examples.lean)

`toBinaryBall? G` rounds the exact midpoint to nearest even in G.
It delegates to `Approx.Ball.withBinaryRadius?` to add the center
displacement to the half-width and round that sum upward. A nonfinite
center or insufficient finite radius range makes the conversion fail.
`storage_spec` proves the displacement bound on successful readback.
`ball_roundtrip_mem` guarantees containment even when the final interval
uses a third format. `exactBall_mem` gives equivalence when readback
recovers both exact fields. `realBall_subset` works with arbitrary real
balls given containment of their two extrema. `store_sum_mem` composes
storage with the real sum enclosure.

For [1, 1 + 2⁻²³], binary32 rounds the midpoint to 1 and needs radius
2⁻²³. Converting back extends the interval to the left by 2⁻²³.
Binary64 can store the midpoint and radius 2⁻²⁴ exactly and the tested
binary32 round trip preserves the input.

These pure functions use the default IEEE delivery model. Interval membership
does not observe flags, NaN payloads, or the sign of zero. The scalar
`Binary.*With` functions retain per-operation flags.

## Element arithmetic

[Algorithms](../../../../Silmaril/Numeric/Interval/Arithmetic/Defs.lean) ·
[Enclosures](../../../../Silmaril/Numeric/Interval/Arithmetic/Thms.lean) ·
[Stress tests](../../../../Silmaril/Numeric/Interval/Arithmetic/Examples.lean)

The binary operations normalize both inputs. Invalid takes precedence over
empty. For two nonempty intervals, any infinite endpoint makes the result
entire. This deliberately sacrifices tightness, including for a singleton at
infinity. A divisor containing either zero also gives entire, even for the
singleton zero. No split or disconnected quotient is represented.

`binary_mem_ext` covers defined extended pairs. `Op.Defined` excludes
opposite infinities in sums, like infinities in differences, zero times
infinity, division by zero, and infinity divided by infinity. The result
encloses every defined image even if other pairs are undefined. No image
value is specified for those pairs. The theorem does not interpret Mathlib's
totalizations at indeterminate forms as numerical answers.

For finite bounds, addition uses two directed IEEE sums, preserving their
zero signs. Subtraction uses crossed endpoints. Multiplication takes the
extrema of the four exact rational corners. Division reverses the exact
reciprocal endpoints on either side of zero before forming the product.
Rational extrema are delivered outwards just once. These real enclosures
do not specify the bit patterns or exception flags of evaluating an IEEE
operation on each interior element.

Square uses the diagonal of the product and includes the interior minimum
at zero. Unbounded input gives [0, +∞]. Square root clips the lower bound
at zero and returns empty for a strictly negative upper bound. Its IEEE
endpoint deliveries enclose real roots of nonnegative elements, including
irrational roots. Positive infinity is preserved. `square_ofBall_mem`
composes the checked ball conversion with the square enclosure.

### Shape at gradual underflow

Let δ be the smallest positive subnormal (2⁻¹⁴⁹ or 2⁻¹⁰⁷⁴) and
I = [−δ, δ]. The independent product has exact range [−δ², δ²].
Its directed hull is I. Squaring a single element gives [0, δ²] with
directed hull [0, δ]. The four kernel checks compare packed endpoints
in both formats. The general theorems assert containment, without a
global minimal-width claim.

## Common upward rounding on XMM lanes

[Sign reflection](../../../../Silmaril/Numeric/Interval/Reflection/Thms.lean) ·
[Packed operations](../../../../Silmaril/X86/Intrinsics/Interval/Defs.lean) ·
[Scalarization](../../../../Silmaril/X86/Intrinsics/Interval/Thms.lean) ·
[Checks](../../../../Silmaril/X86/Intrinsics/Interval/Examples.lean) ·
[Shared x86 profile](x86-intrinsics.md)

`Silmaril.X86.Intrinsics.IntervalAdd` uses the shared `FP.pack`,
`FP.arith` and `FP.read` for one interval per XMM register. With
`pd` (binary64) the slots from low to high are (−lo, hi). With
`ps` (binary32) they are (−lo, hi, hi, hi). Repeating the upper
sum makes the spare slots redundant in the union of flags.

Both slots add with supplied upward rounding, all lanes active and
exceptions unsuppressed. For finite encoded inputs a and b,

    −addUp(−a, −b) = addDown(a, b)

holds on packed bits and the two operations raise identical IEEE flags.
The proof reflects both magnitude grids, the overflow choice and the
IEEE sign of an exact zero. On cancellation the upward sum is +0,
so decoding gives −0 at the lower endpoint. Equality of real values
alone would lose this fact.

`packed_eq_scalar` proves equality of both endpoints and all five
new flags with the two directed scalar additions. It uses the x86
profile's non-NaN delivery theorem and the lane read and flag laws.
`add_eq_scalar` extends the result to all inputs by guarding before
arithmetic. Invalid, empty and unbounded cases use the numeric
policy and raise no new flags. `add_value` identifies the result with
`Interval.add`, so the element enclosure follows without any
register reasoning at the call site.

`checked_iff` specifies acceptance and sticky status exactly. The caller
must supply upward rounding, tininess after rounding, all traps masked,
denormals-are-zero disabled and flush-to-zero disabled. The result
unions the previous status with the new flags and leaves the other
environment attributes unchanged. For example, adding the smallest
positive subnormal to [−1, 1] gives [−1, nextUp(1)] with inexact
in both formats. Discarding the subnormal input would lose the upper
enclosure.

The proof concerns pure typed register images for packed addition.
It does not validate the caller's settings against MXCSR, model
the x86 denormal-operand status bit or traps, implement a decoder,
select hardware, or establish a performance claim. No packed
subtraction, multiplication, division or square root is claimed.

### Portable lane expression

[Definitions](../../../../Silmaril/X86/Intrinsics/Interval/Vec/Defs.lean) ·
[Equivalence](../../../../Silmaril/X86/Intrinsics/Interval/Vec/Thms.lean) ·
[Checks](../../../../Silmaril/X86/Intrinsics/Interval/Vec/Examples.lean)

Import `Silmaril.X86.Intrinsics.Interval.Vec.Thms` to express the same
finite sum as `Vec.IEEE.add` on reflected endpoint tuples.
`arith_eq_upward` identifies the complete XMM image packed with
`Packed.packVec` and the five flags of **each** lane. All slots are
active, rounding is supplied upward and flags are unsuppressed.
Finiteness of all four source endpoints rules out NaN delivery. The
sum may overflow. The caller assumptions of `checked` still apply.

`simp only [devectorize]` reduces a lane of `upward` to the IEEE
addition selected by its slot. `upward_eq_scalar` decodes the image,
unions the flags and recovers the two directed scalar sums. The
binary32 example checks that adding [0, minSubnormal] to [−1, 1]
raises inexact only in the three upper slots. The binary64 example
checks the stored positive zero on cancellation. Both compare the
entire 128-bit word. The numeric core and the base interval addition
headers remain independent of the portable tuple API.

### Why upward here? What about nearest-even?

Enclosure requires rounding **outward**. For [l, u] + [v, w], the
packed kernel computes the upper bound as RU(u + w) and the lower
bound as −RU((−l) + (−v)) = RD(l + v), where RU and RD round toward
+∞ and −∞. Storing the negated lower endpoint lets both lanes use
one direction. In binary32, 1 + 2⁻²⁴ is halfway between 1 and
1 + 2⁻²³. The [regression](../../../../Silmaril/X86/Intrinsics/Interval/Vec/Examples.lean)
adds these singleton inputs. Nearest-even yields [1, 1], which excludes
the exact sum. The upward kernel yields [1, 1 + 2⁻²³].

For ordinary SSE packed addition, the **current** MXCSR.RC selects
the direction. [`MXCSR.reset`](../../../../Silmaril/X86/Float/State.lean)
is `0x1f80` with nearest-even, cleared status, all exceptions masked
and DAZ/FZ off (Intel SDM Vol. 1 §10.2.3). Programs can change RC.
The [stateful scalar model](../../../../Silmaril/X86/Float/Semantics.lean)
reads `m.rounding`. The [pure intrinsic](../../../../Silmaril/X86/Intrinsics/FP/Defs.lean)
takes `.supplied mode` and retains the five new IEEE flags per lane.
Embedded rounding implies flag suppression on forms that support it.
Masking traps and suppressing flags are separate controls.

### Standard Wasm SIMD addition

[WebAssembly Core](https://webassembly.github.io/spec/core/exec/numerics.html)
fixes `f32x4.add` and `f64x2.add` to nearest, ties to even, with
gradual underflow. There is no ambient rounding control or observable
IEEE status or floating-point exception trap for these operations.
This gives a comparison for ordinary addition. The midpoint above
rules out using standard Wasm add alone for the upward interval kernel.

* Import [`Silmaril.Wasm.Execution.VecAdd.Thms`](../../../../Silmaril/Wasm/Execution/VecAdd/Thms.lean)
  for the Wasm-only adapter. [`VecAdd.supported`](../../../../Silmaril/Wasm/Execution/VecAdd/Defs.lean)
  requires two finite inputs and `F32.AddNoOverflow` or `F64.AddNoOverflow`
  in every lane. `VecAdd.canonical` proves that `vbinopFloat` returns
  `some` of the packed `Vec.IEEE.add` values. The
  [scalar proof](../../../../Silmaril/Proofs/Wasm/Execution/VecAdd/Scalar.lean)
  uses [`add_deliver`](../../../../Silmaril/Numeric/Ieee754/Std/CoreBridge.lean)
  for rational values and recovers the sign separately to distinguish
  the two zeros.
* Import [`Silmaril.X86.Intrinsics.WasmAdd.Thms`](../../../../Silmaril/X86/Intrinsics/WasmAdd/Thms.lean)
  for the XMM comparison. `WasmAdd.value_eq` uses
  [`VecBridge.arith_portable`](../../../../Silmaril/X86/Intrinsics/VecBridge/Thms.lean)
  with all lanes active and supplied nearest-even. The premises imply
  non-NaN delivery in every evaluated lane. `WasmAdd.canonical` compares
  all 128 bits, including signed zeros and subnormals. `WasmAdd.admitted`
  gives membership in [`VecFloatBinOpRel`](../../../../Silmaril/Wasm/Numerics/VectorProfile.lean)
  for every profile. This supplies the premise of
  [`VectorStep.vecFloatBinOp`](../../../../Silmaril/Wasm/Execution/Core/Step/Vector.lean)
  and rules out its empty-result trap premise. The x86 flags are projected
  away. These results concern the models only.

The [canonical evaluator](../../../../Silmaril/Wasm/Numerics/Vector.lean)
chooses a positive canonical arithmetic NaN. The specification relation
allows either sign of a canonical NaN when all NaN inputs are canonical
(also when there are none), and any arithmetic NaN otherwise.
The [XMM examples](../../../../Silmaril/X86/Intrinsics/WasmAdd/Examples.lean)
show a payload that survives in the x86 model, differs from the canonical
Wasm result and is admitted by the Wasm specification profile. The existing
[scalar profile admission proofs](../../../../Silmaril/Numeric/Float/Wasm.lean)
cover NaNs for a different arithmetic implementation. The packed comparison
above excludes NaNs, infinities and overflow. [Relaxed SIMD](../../../../Silmaril/Wasm/Numerics/Relaxed.lean)
uses profile choices for separate operators, such as fused versus unfused
multiply-add. Those choices do not change standard add.

The [SIMD integer comparison](vec.md#standard-wasm-simd-and-xmm-integer-addition-and-subtraction)
uses the same low-lane-first layout. Modular and saturating addition and
subtraction agree on all inputs for the listed forms.

## Check

```bash
lake build --wfail +Silmaril.Numeric.Interval.{Thms,Examples,Arithmetic.Thms,Arithmetic.Examples}
lake build --wfail +Silmaril.Numeric.Interval.Storage.{Thms,Examples}
lake build --wfail +Silmaril.X86.Intrinsics.Interval.{Thms,Examples,Vec.Thms,Vec.Examples}
lake build --wfail +Silmaril.X86.Intrinsics.WasmAdd.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.WasmAdd.Examples
for m in Silmaril.Numeric.Interval.{Defs,Thms,Examples,Arithmetic.{Defs,Thms,Examples}} \
         Silmaril.Numeric.Interval.Storage.{Defs,Thms,Examples} \
         Silmaril.Proofs.Numeric.Interval.{Core,Arithmetic.{Binary,Unary},Reflection,Storage} \
         Silmaril.Numeric.Interval.Reflection.Thms \
         Silmaril.X86.Intrinsics.Interval.{Defs,Thms,Examples} \
         Silmaril.X86.Intrinsics.Interval.Vec.{Defs,Thms,Examples} \
         Silmaril.Proofs.X86.Intrinsics.Interval.{Add,Vec}; do
  SILMARIL_REPLAY_MODULE=$m lake env lean tools/compiler-explorer/Replay.lean || exit 1
done
```

The replay driver checks each module against its imports in a separate
process with Lean's kernel.
