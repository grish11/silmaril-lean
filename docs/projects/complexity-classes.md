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

## Set-valued classes

[`Complexity.Set`](../../Silmaril/Computability/Complexity/Set.lean) exposes `ClassSet.P`, `ClassSet.NP`, `ClassSet.coNP`, `ClassSet.PSPACE`, and `ClassSet.EXPTIME` as literal `Set (Set Nat)` values. Membership unfolds to the canonical binary Nat-input predicates, and `SetThms` proves the actual subset `P ⊆ EXPTIME` plus PSPACE complement closure. `coNP'` is the complement-dual set definition, with `coNP_eq_complement_dual` connecting it to the machine definition.

`BitSet` is `Set (List Bool)`. `bitsNatLanguage` uses the existing final-`true` sentinel encoding from `Computability.Pds.Represent`, so empty lists, leading zero bits, and bit length are preserved. `ByteSet` is `Set (List UInt8)`. `bytesNatLanguage` uses `Carrier.natCode`, the existing bijective base-257 code, so empty and leading-zero byte strings are preserved. The membership bridges are proved for both transports, and class inclusion transports are stated for the proved `P ⊆ EXPTIME` result. These are extensional representation transports. They do not claim resource-preserving equivalence with native bit-list or byte-list machines.

`firstOrderArithmetic` is the set of Nat languages obtained from one-free-variable formulas `Formula 1` in the existing standard arithmetic syntax and semantics. Parameters are absent in this first API. `SigmaArithmetic level` and `PiArithmetic level` retain the existing prenex hierarchy distinction. No complexity containment is inferred from formula definability.

`Complexity.SetComputable` adds `COMPUTABLE`, defined by a total computable Boolean characteristic function. Its closure API covers complement, union, intersection, difference, computable preimages, guarded constant shifts, and bounded Minkowski sums. `FiniteSets` and `SingletonSets` are first-class set-valued classes, with `singletonEmbedding : Nat → NatSet` as an injective embedding. The checked inclusions are `SingletonSets ⊆ FiniteSets ⊆ COMPUTABLE` and `FiniteSets ⊆ firstOrderArithmetic`, so singleton languages inherit both computability and first-order definability.

`productSet A B` has separate zero and positive membership theorems. Its zero case records the required nonemptiness disjunction, while the positive case uses a bounded divisor split. The current product computability theorem is a classical per-set construction because the zero branch contains `A.Nonempty` and `B.Nonempty` propositions. This does not provide an effective uniform transformer on arbitrary decider codes. General unbounded images, projections, and truncated-subtraction closures are not exported.

`coNP` is defined by complementing the language in the `NP` predicate. `coNP_def` exposes that definition as a theorem.

`PSPACE` is based on [`CappedSpace.Machine`](../../Silmaril/Computability/CappedSpace/Defs.lean). A `SpaceDecider` supplies a polynomial cap, a finite bound on cap-respecting configurations for each input, a cap-respecting halt for each input, and an exact answer for every cap-respecting halt. The configuration bound is what justifies the existing bounded decision theorem. `pspace_complement` flips only the terminal Boolean and preserves the machine, cap, and configuration bound.

## Checked relationships

`p_subset_exptime` lifts any polynomially clocked total TM2 decider to the exponential clock using `n < 2^n`. `pspace_complement` proves closure under complement for the capped deterministic model. The `Examples` module checks these APIs at their public entry points.

## Deferred obligations

The converse for the legacy one-clock predicates remains open. Raising the size cap to dominate the compiled runtime can admit new accepting pairs. A proof along that route would need a charged size filter enforcing the original cap, or a simulation that fits the original shared clock.

An explicit TM2 embedding of deterministic deciders into certificate verifiers remains open. A nondeterministic TM equivalence requires a branching machine and a simulation theorem. Resource-preserving composition lemmas are needed for closure under reductions, union, intersection, or polynomial-time many-one transformations. Replacing `Nat.pair` with a canonical binary concatenation codec would require a size bound for that codec.

The set statements `P ⊆ NP`, `P ⊆ coNP`, `NP ⊆ PSPACE`, `coNP ⊆ PSPACE`, and `PSPACE ⊆ EXPTIME` are intentionally not exported yet. The current repository has no charged deterministic-to-certificate TM2 embedding, no nondeterministic or certificate-to-capped-space simulation, and no capped-configuration time clock. Adding these names without those bridges would assert unproved relationships.

PSPACE-to-time consequences require a model-specific configuration cardinality theorem and a clock for the exhaustive bounded simulation. EXPTIME and PSPACE comparisons therefore remain open. Alternating pushdown complexity is a planned view-level bridge and does not belong in the automata or grammar modules in this change.

The API deliberately has no arbitrary host-language evaluator or uncharged predicate in its decision definitions. All charged computation enters through the fixed TM2 transition system or the capped transition system.

References include [Mathlib's Turing-machine computability API](https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Computability/TuringMachine), [CSLib](https://github.com/leanprover/cslib), and the repository's measured-family bounds in [`MeasuredFamily.Thms`](../../Silmaril/Computability/MeasuredFamily/Thms.lean).
