# Resource-bounded language classes

The first complexity-class API is in [`Silmaril.Computability.Complexity.Defs`](../../Silmaril/Computability/Complexity/Defs.lean) and its checked relationships are in [`Thms`](../../Silmaril/Computability/Complexity/Thms.lean). The examples module is [`Examples`](../../Silmaril/Computability/Complexity/Examples.lean).

## Current model

Inputs are natural numbers encoded as finite Boolean words. `InputEncoding.binary` uses `Nat.bits`, with the least significant bit first and no redundant most significant zeros. `InputEncoding.unary` uses one `true` symbol per successor. The measured size is the word length. A program is a fixed finite `Turing.FinTM2` machine whose transition count is the inclusive first-halt cost from [`UniformHaltingClock`](../../Silmaril/Computability/UniformHaltingClock/Defs.lean).

`P` and `EXPTIME` use `HasTimeDecider`. A decider must halt with a Boolean result on every input, and the result must agree with the language. A polynomial clock has the explicit form `C * (n + 1)^d`, with `C > 0`. The exponential clock is `2 ^ (C * (n + 1)^d)`, which fixes the intended `2^{n^{O(1)}}` convention while covering size zero.

`HasClockedRecognizer` remains available for accepts-by-deadline semantics. Its bound applies to true instances only. The theorem `hasClockedRecognizer_iff_hasTimeDecider` requires a certified clock compiler before treating it as equivalent to a total decider.

`NP` is the accepting polynomial-certificate formulation with independent clocks for pair length and runtime. For an input `n` and a certificate `w`, the verifier receives the word for `Nat.pair n w`. The cap bounds the length of that entire word in terms of the word length of `n`. The runtime clock bounds transitions to an accepting halt in terms of the pair word length.

`HasTotalPolynomialVerifier` keeps the pair-length cap and requires a Boolean result on every encoded input within an independent polynomial runtime clock. The `verified` predicate is the acceptance specification of that fixed TM2 program. `np_iff_hasTotalPolynomialVerifier` proves the equivalence. In the reverse direction, a certificate is verified exactly when its run has an accepting halt within the verifier's runtime clock, by totality and `Program.Returns.result_unique`.

`hasPolynomialDecider_acceptsWithin` invokes `PolynomialTally.compiler`, which constructs the deadline as a unary TM2 fuel stack and runs the bounded source simulator. Its Boolean result detects an accepting first halt within the inclusive deadline, and its runtime clock charges setup and simulation. `np_has_total_certificate_checker` applies that construction while preserving the original cap on pair length.

`HasPolynomialCertificate` and `NP_total` retain their original one-clock definitions. `HasPolynomialCertificate.toNP` and `hasTotalPolynomialVerifier_of_np_total` reuse the legacy clock in both positions. `hasPolynomialCertificate_of_np_total` preserves the one-clock implication.

`coNP` is defined by complementing the language in the `NP` predicate. `coNP_def` exposes that definition as a theorem.

`PSPACE` is based on [`CappedSpace.Machine`](../../Silmaril/Computability/CappedSpace/Defs.lean). A `SpaceDecider` supplies a polynomial cap, a finite bound on cap-respecting configurations for each input, a cap-respecting halt for each input, and an exact answer for every cap-respecting halt. The configuration bound is what justifies the existing bounded decision theorem. `pspace_complement` flips only the terminal Boolean and preserves the machine, cap, and configuration bound.

## Checked relationships

`p_subset_exptime` lifts any polynomially clocked total TM2 decider to the exponential clock using `n < 2^n`. `pspace_complement` proves closure under complement for the capped deterministic model. The `Examples` module checks these APIs at their public entry points.

## Deferred obligations

The converse for the legacy one-clock predicates remains open. Raising the size cap to dominate the compiled runtime can admit new accepting pairs. A proof along that route would need a charged size filter enforcing the original cap, or a simulation that fits the original shared clock.

An explicit TM2 embedding of deterministic deciders into certificate verifiers remains open. A nondeterministic TM equivalence requires a branching machine and a simulation theorem. Resource-preserving composition lemmas are needed for closure under reductions, union, intersection, or polynomial-time many-one transformations. Replacing `Nat.pair` with a canonical binary concatenation codec would require a size bound for that codec.

PSPACE-to-time consequences require a model-specific configuration cardinality theorem and a clock for the exhaustive bounded simulation. EXPTIME and PSPACE comparisons therefore remain open. Alternating pushdown complexity is a planned view-level bridge and does not belong in the automata or grammar modules in this change.

The API deliberately has no arbitrary host-language evaluator or uncharged predicate in its decision definitions. All charged computation enters through the fixed TM2 transition system or the capped transition system.

References include [Mathlib's Turing-machine computability API](https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Computability/TuringMachine), [CSLib](https://github.com/leanprover/cslib), and the repository's measured-family bounds in [`MeasuredFamily.Thms`](../../Silmaril/Computability/MeasuredFamily/Thms.lean).
