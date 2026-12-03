# Resource-bounded language classes

The first complexity-class API is in [`Silmaril.Computability.Complexity.Defs`](../../Silmaril/Computability/Complexity/Defs.lean) and its checked relationships are in [`Thms`](../../Silmaril/Computability/Complexity/Thms.lean). The examples module is [`Examples`](../../Silmaril/Computability/Complexity/Examples.lean).

## Current model

Inputs are natural numbers encoded as finite Boolean words. `InputEncoding.binary` uses `Nat.bits`, with the least significant bit first and no redundant most significant zeros. `InputEncoding.unary` uses one `true` symbol per successor. The measured size is the word length. A program is a fixed finite `Turing.FinTM2` machine whose transition count is the inclusive first-halt cost from [`UniformHaltingClock`](../../Silmaril/Computability/UniformHaltingClock/Defs.lean).

`P` and `EXPTIME` use `HasTimeDecider`. A decider must halt with a Boolean result on every input, and the result must agree with the language. A polynomial clock has the explicit form `C * (n + 1)^d`, with `C > 0`. The exponential clock is `2 ^ (C * (n + 1)^d)`, which fixes the intended `2^{n^{O(1)}}` convention while covering size zero.

`HasClockedRecognizer` remains available for accepts-by-deadline semantics. Its bound applies to true instances only. The theorem `hasClockedRecognizer_iff_hasTimeDecider` requires a certified clock compiler before treating it as equivalent to a total decider.

`NP` is currently the polynomial-certificate formulation. A witness is a natural number `w` and the verifier receives `Nat.pair input w`. The API charges both the certificate word length and the verifier's accepting transition count. It does not assert an equivalence with a nondeterministic TM.

`NP_total` adds a charged total-checker formulation. It supplies a Boolean result for every encoded input within the same polynomial clock, and a language specification tied to those results. `np_total_subset_np` proves that this all-input checker implies the existing accepting-certificate formulation. The proof uses `Program.Returns.result_unique` to connect an accepting result to the total checker result. The `verified` predicate is constrained by that TM2 contract and carries no independent computation cost.

`hasPolynomialDecider_acceptsWithin` is the simulation-backed primitive for totalization. It invokes the existing `PolynomialTally.compiler`, which constructs the deadline as a unary TM2 fuel stack and runs the bounded source simulator. Its Boolean result is equivalent to an accepting first halt within the inclusive deadline, and its runtime pays the setup and simulation overhead through a polynomial clock. `np_has_total_certificate_checker` applies this primitive to an NP verifier. It preserves the original certificate-length cap and returns a separately quantified polynomial runtime clock for the total checker.

`coNP` is defined by complementing the language in the `NP` predicate. `coNP_def` exposes that definition as a theorem.

`PSPACE` is based on [`CappedSpace.Machine`](../../Silmaril/Computability/CappedSpace/Defs.lean). A `SpaceDecider` supplies a polynomial cap, a finite bound on cap-respecting configurations for each input, a cap-respecting halt for each input, and an exact answer for every cap-respecting halt. The configuration bound is what justifies the existing bounded decision theorem. `pspace_complement` flips only the terminal Boolean and preserves the machine, cap, and configuration bound.

## Checked relationships

`p_subset_exptime` lifts any polynomially clocked total TM2 decider to the exponential clock using `n < 2^n`. `pspace_complement` proves closure under complement for the capped deterministic model. The `Examples` module checks these APIs at their public entry points.

## Deferred obligations

The result does not yet inhabit the older `NP_total` predicate, whose current record requires one clock to bound both verifier runtime and permitted pair size. A follow-up can either strengthen that predicate to carry separate clocks or prove a polynomial clock domination lemma that combines the two clocks. An explicit TM2 embedding that takes a deterministic decider and constructs a verifier which reads and ignores a one-branch certificate remains open. A nondeterministic TM equivalence still requires a branching machine and a simulation theorem. Resource-preserving composition lemmas are needed before claiming closure under reductions, union, intersection, or polynomial-time many-one transformations. A canonical binary concatenation codec with a proved size bound is still needed if `Nat.pair` is replaced.

PSPACE-to-time consequences require a model-specific configuration cardinality theorem and a clock for the exhaustive bounded simulation. EXPTIME and PSPACE comparisons therefore remain open. Alternating pushdown complexity is a planned view-level bridge and does not belong in the automata or grammar modules in this change.

The API deliberately has no arbitrary host-language evaluator or uncharged predicate in its decision definitions. All charged computation enters through the fixed TM2 transition system or the capped transition system.

References include [Mathlib's Turing-machine computability API](https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Computability/TuringMachine), [CSLib](https://github.com/leanprover/cslib), and the repository's measured-family bounds in [`MeasuredFamily.Thms`](../../Silmaril/Computability/MeasuredFamily/Thms.lean).
