# TLA+ exact decimals, the Reals signature and real arithmetic

## Reference

*Specifying Systems* §16.1.11 predefines decimal literals:
`c₁⋯cₘ.d₁⋯dₙ` equals `c₁⋯cₘd₁⋯dₙ / 10ⁿ`, using the division of the
ProtoReals module. §18.4 requires `Nat ⊆ Int ⊆ Real`. Figure 18.5
defines `Real` as a complete ordered field containing the naturals, and
`a / b` as `CHOOSE c ∈ Real : a = b * c`. Figure 18.8 re-exports `Real`, `/`
and `Infinity` from ProtoReals in the Reals module. The arithmetic and order
operators of Naturals are the same ProtoReals operators on every real.
Figure 18.6 defines `+`, `-`, `*`, `^` and `\leq` as the ProtoReals operators,
`a \geq b` as `b \leq a`, `a < b` as `(a \leq b) /\ (a # b)` and `a > b` as
`b < a`. Figure 18.7 defines `-. a` as `0 - a`. In Fig. 18.5b, ProtoReals
`a + b` and `a * b` apply the chosen field's operations. `a - b` is the real `c`
with `c + b = a`, and `a \leq b` is a CASE whose first arm is the field order
on two reals. The other arms cover `Infinity`, `MinusInfinity` and `a = b`.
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

## Ordered-field operations

`Value.realAdd`, `realSub`, `realMul`, `realNeg`, `realLe` and `realLt`
decode both operands with `asReal` and compute in `ℝ`. An integral result is
again the tagged integer, because `Value.real` normalizes it. The operand pair
can be two integers, two non-integral reals or one of each. `realLt` is
`realLe` together with inequality, following Fig. 18.6.
[Definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Defs.lean) ·
[Laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/Data/Tagged/Reals.lean)

| Law | Statement |
| --- | --- |
| Denotation | `realAdd_real`, `realSub_real`, `realMul_real`, `realNeg_real`: `real a ∘ real b = real (a ∘ b)` for every `a b : ℝ`. `realLe_real` and `realLt_real` give `ofProp (a ≤ b)` and `ofProp (a < b)`. |
| Mixed operands | `realAdd_real_integer`, `realMul_integer_real`, `realLe_real_integer`, `realLt_integer_real` use the cast `(n : ℝ)` for the integer operand. |
| Integer conservativity | `realAdd_eq_add`, `realSub_eq_sub`, `realMul_eq_mul`, `realLe_eq_le`, `realLt_eq_lt`: the real operation equals the integer one unless both operands are reals and one is non-integral. `realNeg_eq_intNeg` has the unary form. `realAdd_integer` and its companions give the integer equations. |
| Non-real operands | `realAdd_bad_left`/`_right`, `realSub_bad_left`, `realMul_bad_right`, `realNeg_bad` and `realLe_bad_left` return the caller's policy on the original operands. They use the tags `.add`, `.sub`, `.mul`, `.intNeg` and `.le` of the integer operations. |
| Reflexive order | `realLe_self`: `x \leq x` is `TRUE` for every value. This is the reference `a = b` arm. |

The policy branch is the integer operations' branch. An operand that is not a
real gives the same policy call in both profiles. `Infinity` and
`MinusInfinity` have no interpretation, so their `\leq` and `-` arms are not
modeled. Values outside `Real` other than equal operands receive policy
results, which may differ from those arms.

In `RealSource`, `lift` sends the pinned Naturals members `+`, `-`, `*`, `<`,
`>`, `\leq` and `\geq` and the Integers member `-.` to these operations. It
selects by full declaration identity. `Nat`, `Int`, `^`, `%`, `\div` and `..`
keep their integer primitives. `RealSource.operatorAt_of_integer` states this
table. `RealSource.external_conservative` applies at every attested Naturals and
Integers identity: on arguments that are each a tagged integer or outside
`Real`, the real profile's interpretation equals the integer profile's.
`IntegerSource` is unchanged.
[Profile proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/DataElab/RealSource.lean)

## Source gate

The gate downloads the pinned `Naturals`, `Integers` and `Reals` files and
checks their SHA-256 hashes. Two Lean gates check fixture modules against
these files. Each resolves the full source bytes and the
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

### Ordered-field fixture

The arithmetic gate also checks every attested Naturals and Integers member
against the profile table. The eight ordered-field members map to real
primitives. The other six keep the integer primitive, and the full-source unit
IDs have no interpretation. It checks resolved uses of `+`, `-`, `-.`, `*`, `<`,
`>`, `\leq`, `\geq`, `^` and `..` in both registries. All 21 definitions have
constant level.
[Source fixture](../../tests/semantics/tla-real-source/RealArithmetic.tla) ·
[Lean gate](../../tests/semantics/tla-real-source/RealArithmetic.lean)

| Source | Checked result |
| --- | --- |
| `1.5 + 2.25 = 3.75`, `0.5 + 1 = 1.5`, `1 - 0.25 = 0.75`, `0.5 * 0.5 = 0.25` | `TRUE` |
| `-0.5 = 0 - 0.5` | `TRUE` |
| `0.5 + 0.5` / `0.5 + 0.5 \in Int` | integer `1` / `TRUE` |
| `3 * 0.5` | `real (3/2)` |
| `2 + 3 * 4 - 1` | integer `13` |
| `0.5 < 1`, `1.5 \leq 1.50`, `2 > 1.99`, `-1 < -0.5` | `TRUE` |
| `1.5 < 1.50`, `0.1 \geq 0.2` | `FALSE` |
| `TRUE + 0.5`, `-{}`, `{} \leq 0.5` | `.add`, `.intNeg`, `.le` policy on the original operands |
| `{} \leq {}` | `TRUE` by the reflexive arm |
| `0.5 ^ 2`, `0.5 .. 2` | integer `.pow` and `.interval` policy: these are not extended |
| Local `a + b == 42`, `a < b == FALSE` | `0.5 + 0.5` gives 42 and `0.5 < 1` gives `FALSE` |
| `+` from a same-named `Naturals` signature under a foreign ID | rejected by level checking, and by lowering at the call site |
| `0.5 + 1` in the integer profile | rejected as an unsupported literal at the operand |

With `--sany`, the pinned JavaCC parser accepts both fixtures and SANY gives
every listed definition constant level.

## Remaining work

- `^` on reals (Fig. 18.5b). The four axioms and the continuity condition
  determine `a^b` for `a > 0`, for `b > 0`, and for `a # 0` with `b ∈ Int`.
  The profile keeps the integer contract, so `0.5 ^ 2` gives the `.pow` policy.
- `..` with non-integral bounds. Fig. 18.6 defines `a .. b` as
  `{i ∈ Int : a ≤ i ∧ i ≤ b}`, which holds for real bounds. The profile keeps
  the integer contract and gives the `.interval` policy.
- `\div` and `%` keep the integer contract with a positive integer divisor,
  where Fig. 18.6 states their equation. The reference `CHOOSE` can also have
  witnesses for some non-integral operands. Those cases are not modeled.
- `Infinity`, `MinusInfinity`, `-Infinity` and their stipulated order and
  subtraction cases. They are not interpreted here and no rule for them is
  assumed.
- Exponent notation and base-prefixed fractional parts. TLA+ has no exponent
  literal, and the parser rejects base-prefixed decimal pieces.
- A proof that the tagged operators on `SetData.reals` satisfy every
  `IsModelOfReals` conjunct, including least upper bounds of tagged sets.
- TLC does not evaluate reals. No tool comparison of values is claimed, and
  neither fixture is run under TLC.

Run `python3 -I tests/semantics/tla-real-source/check.py` with the pinned Lean
toolchain, and add `--sany` when a JDK and Ant are available. The gate builds
with `--wfail` and audits the transitive axioms of the reusable and source
theorems against `propext`, `Classical.choice` and `Quot.sound`.
