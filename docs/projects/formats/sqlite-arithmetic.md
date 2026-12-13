# Binary64 and SQLite numeric expressions

`Silmaril.IEEE754.Real` and `Silmaril.SQLite.Real` share the original
`Silmaril.SQLite.Relational.Real` declaration. Equality compares bits.
The non-NaN carrier distinguishes signed zeros and admits both infinities.
Negation flips the sign bit directly. The kernel proof of
`Real.signFlip_isNaN` shows that this preserves NaN classification for
every bit pattern through unpacking and repacking in Lean's Float model.
`Real.neg_bits` specifies the result and `Real.neg_neg` proves involution.

## IEEE 754 words and arithmetic

[Bits64](../../../Silmaril/Prelude/IEEE754/Bits64/Defs.lean) works directly
with `UInt64`. It classifies finite normal and subnormal numbers, both
zeros, infinities and NaNs. For a NaN, inspect the original word with
`signBit`, `isCanonicalNaN`, `isNoncanonicalNaN`, `isQuietNaN`,
`isSignalingNaN` and `payload`. The payload excludes the quiet bit.

`negRaw` flips only the sign, even for signaling NaNs. The binary
operators `addRaw`, `subRaw`, `mulRaw` and `divRaw` return the bits
exposed by Lean's Float operations. Hardware NaNs may have either sign
and different payloads. Both Lean's model and its
[pinned runtime conversions](https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/runtime/object.cpp#L2017-L2034)
canonicalize them. A Float round trip cannot recover the input NaN bits.
`neg`, `add`, `sub`, `mul` and `div` explicitly produce normalized words.
The [model bridges](../../../Silmaril/Prelude/IEEE754/Bits64/Thms.lean)
specify the field tests, raw arithmetic and validity. Rounding assumes
nearest with ties to even. Floating-point exception flags are outside
the model.

### Real and Real?

`IEEE754.Real?` stores one `UInt64` and an erased validity proof.
`Bits64.valid_model` identifies precisely Lean's valid binary64 encodings.
The only NaN is the positive quiet word `0x7ff8000000000000`.
All other accepted words keep their exact bits, including signed zeros.

| Constructor | NaN input |
| --- | --- |
| `Real.ofBits` | Reject every NaN |
| `Real?.ofBits?` | Accept only the canonical NaN |
| `Real?.ofBits` | Normalize every NaN to the canonical word |

`Real?.toOption` sends NaN to `none` and each other word to `some r`
with the same bits. `ofOption` is its inverse. The
[round-trip and operator theorems](../../../Silmaril/Prelude/IEEE754/Thms.lean)
prove bit preservation and agreement with the lifted checked operators on
`Option Real`. Negation is total on both carriers. Binary operators on
`Real` return `Option Real`. Those on `Real?` return `Real?`.

`Binary64` remains an alias with the previous construction and conversion
names. To inspect a value, match on `x.toOption`. The former `.nan` and
`.real` constructors are functions now. IEEE NaN and SQL NULL have separate
types. The SQL arithmetic conversion `Number.ofFloat?` maps a NaN result
to SQL NULL.

## SQLite operators

Number represents an already numeric INTEGER or REAL operand. Number?
also admits SQL NULL. Binary operators return Number? and propagate NULL.
Lean promotes non-null operands with `some` in chains such as
`(a + b) * c` and `a * (b + c)`. Unary minus preserves nullability. TEXT/BLOB conversion, column affinity,
literal parsing, constant folding and SQL comparisons are outside this API.

* Integer addition, subtraction, multiplication and division use exact
  integer intermediates. Division truncates toward zero. Overflow, including
  the minimum integer divided by −1, recomputes with separately rounded REAL
  operands. A REAL operand also selects binary64 arithmetic.
* Division by either zero and computations yielding NaN return NULL.
  Infinite results remain REAL.
* Remainder converts both operands to signed 64-bit integers by truncation
  and saturation. A converted zero divisor gives NULL. The remainder has
  the dividend's sign when nonzero. Either REAL operand gives a REAL result.
* Negating the minimum integer gives REAL 2⁶³. SQLite evaluates unary minus
  on a bound REAL as subtraction from zero, so both signed zeros give +0.

See [SQLite expressions](https://sqlite.org/lang_expr.html#operators_and_parse_affecting_attributes),
[CAST](https://sqlite.org/lang_expr.html#cast_expressions), and the SQLite
3.46.1 [virtual machine](https://sqlite.org/src/file?name=src/vdbe.c&ci=version-3.46.1)
and [expression compiler](https://sqlite.org/src/file?name=src/expr.c&ci=version-3.46.1).

## Checks

```sh
lake --wfail build +Silmaril.Prelude.IEEE754.Bits64.Examples +Silmaril.Prelude.IEEE754.Examples \
  +Silmaril.Prelude.SQLite.Number.Thms
lake env python3 tests/sqlite/arithmetic.py
```

The headers prove the option round trips and selected arithmetic identities
in Lean's kernel. The Python test checks storage tags and exact REAL bits
against parameterized expressions in the locally installed SQLite. Its
2,020 comparisons passed with SQLite 3.46.1 and 3.54.1. These finite checks do not
establish general equivalence to SQLite or to native floating-point execution.
