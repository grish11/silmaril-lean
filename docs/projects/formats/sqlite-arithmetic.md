# Binary64 and SQLite numeric expressions

`Silmaril.IEEE754.Real` and `Silmaril.SQLite.Real` share the original
`Silmaril.SQLite.Relational.Real` declaration. Equality compares bits.
The non-NaN carrier distinguishes signed zeros and admits both infinities.
Negation flips the sign bit directly. The kernel proof of
`Real.signFlip_isNaN` shows that this preserves NaN classification for
every bit pattern through unpacking and repacking in Lean's Float model.
`Real.neg_bits` specifies the result and `Real.neg_neg` proves involution.

Binary operators on Real return Option Real, with none for NaN.
IEEE754.Binary64 gives that option a single explicit NaN and total
arithmetic. Encoding NaN discards the sign and payload. Operations use the
pinned Lean Float model and its native runtime, assuming ordinary binary64
rounding to nearest with ties to even. Floating-point exception flags
are outside the model.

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
lake --wfail build +Silmaril.Prelude.IEEE754.Examples +Silmaril.Prelude.SQLite.Number.Thms
lake env python3 tests/sqlite/arithmetic.py
```

The headers prove the option round trips and selected arithmetic identities
in Lean's kernel. The Python test checks storage tags and exact REAL bits
against parameterized expressions in the locally installed SQLite. Its
2,020 comparisons passed with SQLite 3.46.1. These finite checks do not
establish general equivalence to SQLite or to native floating-point execution.
