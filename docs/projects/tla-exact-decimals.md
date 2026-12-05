# TLA+ exact decimals and the Reals signature

## Reference

*Specifying Systems* §16.1.11 predefines decimal literals:
`c₁⋯cₘ.d₁⋯dₙ` equals `c₁⋯cₘd₁⋯dₙ / 10ⁿ`, using the division of the
ProtoReals module. §18.4 requires `Nat ⊆ Int ⊆ Real`. Figure 18.5
defines `Real` as a complete ordered field containing the naturals, and
`a / b` as `CHOOSE c ∈ Real : a = b * c`. Figure 18.8 re-exports `Real`, `/`
and `Infinity` from ProtoReals in the Reals module. The arithmetic and order
operators of Naturals are the same ProtoReals operators on every real.
[Numbers, §16.1.11](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=326) ·
[Numbers modules, §18.4 and Figs. 18.5–18.8](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=362)

## Carrier

`Value.real : ℝ → Value` uses Mathlib's real field, not the rationals.
An integral real is the tagged integer itself. Every other real has a new
`real` kind whose payload is the set of codes of rationals below it (a
Dedekind cut). `Value.real_injective` proves that distinct reals have distinct
values. `Value.real_intCast` proves integer conservativity:
`real (n : ℝ) = integer n`. `asReal` decodes both integers and other
reals, and `asReal_integer` returns the cast integer. Booleans and sets
decode to `none`. `SetData.reals` is the image of `ℝ`, and
`integer_mem_reals` gives `Int ⊆ Real`.
[Definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Defs.lean) ·
[Laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Thms.lean)

`Decimal.value whole digits : ℚ` is
`(whole * 10ⁿ + digits) / 10ⁿ` with `n` the number of fractional digits, and
`Value.decimal` casts it into `ℝ`. No floating point is involved. Normalization:
`Decimal.value_append_zero` removes a trailing zero digit, and
`Value.decimal_zeros` proves that a decimal with only zero fractional digits
is the tagged integer of its whole part. Leading fractional zeroes are
significant. `Value.decimal_eq_div` states the §16.1.11 definition as real
division of the two integer numerals.

`Value.div` returns `real (a / b)` for real operands with `b ≠ 0`.
`div_integer_of_dvd` returns the tagged integer quotient when the divisor
divides the dividend. A zero divisor and non-real operands use the caller's
fixed `Unspecified` policy with the new `div` operation tag. For `0 / 0` the
reference choice is some real. The policy may return any value. For a nonzero
dividend no real witness exists.

## Source profile

`DataElab.RealSource.inputs` extends the attested integer signatures with a
projection of the pinned `Reals` module at
`bc1b506bdcad80bb518bf3776a9161c34ff0fc4c`. Members 0, 1 and 2 are `Real`,
`/` and `Infinity` in source order, and the module `EXTENDS Integers`.
The interpretation table admits `Real` and `/` by full declaration identity.
`Infinity` keeps its identity but has no interpretation, so lowering a use
reports `missingPrimitive` at the call site.

`RealSource.lowerState` checks levels and lowers from the same registry. A
lowering hook turns each decimal literal with a nonempty ASCII-digit
fraction into the attested `/` applied to its numerator and denominator
numerals. `RealSource.eval_decimalTerm` proves that every admitted literal
evaluates to `Value.decimal whole digits` under any tagged policy and
valuation. The hook depends only on the attested identity, so a local
operator named `/` does not change decimal meaning. Other lowering profiles
reject decimal literals as before.
[Profile](../../Silmaril/Logic/Temporal/TLA/DataElab/RealSource/Defs.lean) ·
[Profile laws](../../Silmaril/Logic/Temporal/TLA/DataElab/RealSource/Thms.lean) ·
[Pinned Reals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Reals.tla)

## Source gate

The gate downloads the pinned `Naturals`, `Integers` and `Reals` files and
checks their SHA-256 hashes. It resolves the full source bytes and the
signature projection and compares unit indices, names, kinds, arities,
imports and export counts. It also checks the fixture's resolved uses of `/`,
`Real`, `Int`, `\div` and `Infinity`. All 15 fixture definitions have
constant level. The kernel checks equations on the lowered terms for every
tagged policy and valuation.
[Source fixture](../../tests/semantics/tla-real-source/ExactDecimals.tla) ·
[Lean gate](../../tests/semantics/tla-real-source/ExactDecimals.lean) ·
[Hashes and runner](../../tests/semantics/tla-real-source/check.py)

| Source | Checked result |
| --- | --- |
| `1.0 = 1`, `1.25 = 5 / 4`, `1.10 = 1.1`, `0.001 = 1 / 1000`, `6 / 3 = 2` | `TRUE` |
| `1.05 = 1.5`, `1.25 = 1` | `FALSE` |
| `1.0 \div 1` | integer `1`, by integer conservativity |
| `2.5 \div 2` | integer quotient policy on `[real (5/2), integer 2]` |
| `1 / 0`, `TRUE / 2` | division policy on the original operands |
| `1.25 \in Real`, `7 \in Real` / `1.25 \in Int` | `TRUE` / `FALSE` |
| `Infinity` | rejected: no admitted interpretation |
| Local `a / b == 42` | `5 / 4` gives 42 and `1.25` keeps its decimal value |
| `0.5` in the integer profile | rejected as an unsupported literal |

With `--sany`, the pinned JavaCC parser accepts the fixture and SANY gives
every definition constant level.

## Remaining work

- Naturals arithmetic and order on non-integral reals. `+`, `-`, `*`, `^`, `<`
  and `\leq` still take the integer contracts and give the policy result on
  any non-integral operand, while the reference extends them to all of `Real`.
- Real exponentiation (Fig. 18.5b), `Infinity`, `MinusInfinity`, `-Infinity`
  and their stipulated order and negation cases. They are not interpreted here
  and no rule for them is assumed.
- Exponent notation and base-prefixed fractional parts. TLA+ has no exponent
  literal, and the parser rejects base-prefixed decimal pieces.
- A proof that the tagged operators on `SetData.reals` satisfy every
  `IsModelOfReals` conjunct, including least upper bounds of tagged sets.
- TLC does not evaluate reals. No tool comparison of values is claimed.

Run `python3 -I tests/semantics/tla-real-source/check.py` with the pinned Lean
toolchain, and add `--sany` when a JDK and Ant are available. The gate builds
with `--wfail` and audits the transitive axioms of the reusable and source
theorems against `propext`, `Classical.choice` and `Quot.sound`.
