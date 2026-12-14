# Release/acquire semantics

Yotam Dvir, Ohad Kammar and Ori Lahav, [A Brookes-Style Denotational
Semantics for Release/Acquire Concurrency](https://doi.org/10.1145/3715096),
TOPLAS (2025). Numbering follows the [full author manuscript](https://www.cs.tau.ac.il/~orilahav/papers/toplas25.pdf)
linked from [Lahav's publications](https://www.cs.tau.ac.il/~orilahav/).
The PDF is dated December 2024 and includes Appendices A–F. Its SHA-256 is
`1cfc393c4c84ca12db26f70986e8c8d65115089255b02686b9c3643cf470280f`.
Check the digest if the author updates the URL.

## Coverage

“Defined” records a representation. Only the named results are proved.
Open entries are research obligations, with no placeholder axioms.

| Manuscript | Content | Lean status |
| --- | --- | --- |
| §§2–3 | SC comparison, RA litmus tests and motivation | Background |
| §4, Figs. 4–5 | Typed CBV variables, abstractions, application, finite products and variants, both matches, ground results, let and sequencing | [Typed compositional encoding](Source/Defs.lean) using native product, function and dependent sum types. No deep syntax, syntactic substitution or typing uniqueness proof. |
| §§4–5, Figs. 7–10 | Left-to-right congruences and β/matches, parallel initialization, left/right steps and join, store, read-only and updating RMW, optional silent advancement | [Access](Access/Defs.lean) defines primitive premises and advancement. [Proved](Access/Thms.lean) store, read-only and updating RMW inclusion for C/A, including release preservation. Small-step term machine open. |
| §§5.1, 6.1–2 | Rational timestamps, release views, half-open disjoint intervals, downward pointers, cycles confined to minima, initial states | Defined in [Memory](Memory/Defs.lean). [Proved](Memory/Thms.lean) initial well-formedness, pointer uniqueness, downward joins and path descent (6.5.1 under well-formedness). |
| §§5.2, 6.3–5, Fig. 11 | Advancement equivalence, term/tree shape, preservation and execution invariants, interrupted execution with memory-only growth | Open |
| §§7.1–2 | Higher-order value domains, countable closed trace sets, nonempty chronicles, local vs. environment messages, return, bind, shuffle with memory-relative infimum, store and partial modifiers (load, XCHG, FAA, CAS) | [Frames, validity, singleton observations](Trace/Defs.lean) and the infimum predicate defined. [Operators](Denotation/Defs.lean) and [carrier](Carrier/Defs.lean) defined. [Countability equivalence](Carrier/Thms.lean) proved even for higher-order return types. Infimum existence open. |
| §§7.3–5, Tables 1–2 | Null, generating (loosen, expel, condense), concrete (also stutter, mumble, forward, rewind), abstract (also tighten, absorb, dilute) | [Defined](Closure/Defs.lean). [Proved](Closure/Thms.lean) pull monotonicity (7.6), validity, least closure, monotonicity, idempotence, null and concrete-to-abstract inclusion on common seeds. |
| §§7–8.1, Apps. A/F | Substitution, monotonicity, generating closure, monad laws for concrete and abstract, castling, deferral and retroactive closure | [Proved](Denotation/Thms.lean) monotonicity (7.4) and visible read-only acquire via rewind. Others open. |
| §§8.2–4, Apps. B–D | Context congruence, directional compositionality, operational soundness, concrete interrupted traces, abstract single-transition evaluation, directional adequacy | [Ground](Ground/Thms.lean) proves singleton bind and one fork schedule for C/A. [Publication](Publication/Thms.lean) proves both published and stale observations of a typed concurrent writer/reader. General results open. |
| §8.5, Table 3, App. E | Generalized sequencing, sequencing, symmetric monoidal laws, irrelevant read introduction/elimination, atomic store, write-read deorder, RMW expansion, RMW-RMW, write-RMW, write-write and RMW-write elimination | Open |
| WHILE extension | Finite terminating iterations, shared source interpretation | [Defined](While/Defs.lean) on the common parallel syntax and expression trees. [Proved](While/Thms.lean) sequential embedding, loop-free fragment agreement, unfolding and leastness. [Polling](Polling/Thms.lean) checks a concurrent writer, polling loop, CAS and post-join load. |
| Finite WHILE rules | Independent input, trace and result relation on parallel commands | [Rules](Derivation/Defs.lean) and [proofs](Derivation/Thms.lean) of exact agreement and refinement under replacement of atoms and guards. [Checked polling derivation](Derivation/Tests.lean). |

The paper uses finite location and value alphabets. The memory predicates also
make sense parametrically. A nonempty, causally connected finite memory must
cover every location. Concrete byte instances use `UInt8`.

The operators use the same closure profile recursively, including inside
function spaces. Bind permits increasing intermediate views and memory gaps.
Parallel uses Brookes shuffle, the restricted lower bound and pointwise join.
Primitive RMW seeds test the exact pointer. An undefined modifier leaves
memory untouched. A defined one releases a fresh dovetailing message. Both
return the old value. Byte fetch-and-add wraps modulo 256.

The semantic encoding uses environment projections for variables and
extension by a product for new bindings. Index variants by distinct labels
identified with finite ordinals. Nullary products and variants represent unit
and the empty type. The ordinary binary product represents a fork result.
Type and value formation are in Lean, so the ambient function spaces also
contain non-source-definable inhabitants. Only expressions built with the
source constructors and legitimate variables and constants represent the
paper syntax. No syntactic expressiveness theorem is assumed.

## Observation boundary

A program has a closed ground result. Evaluation asks whether a finite run
can return that value from a specified initial state, hiding the final memory
and view. Contextual refinement quantifies over all closing ground contexts
and initial states. The paper's directional adequacy goes from denotational
inclusion to contextual refinement. Exact interrupted executions concern the
concrete model. Abstract rewrites can change the messages in a trace.
The paper explicitly excludes recursion and loops (§4). Divergence, fairness,
infinite histories, full abstraction and adequacy for WHILE remain outside
the proved scope.

## WHILE profile

[The shared syntax](../While/Expressions/Defs.lean) is interpreted by
`While.denote` with effectful atoms and tests on private inputs. A fork
copies the input and applies a caller-supplied merge to the two results.
The shared-expression specialization has unit private state. Every variable
occurrence is a load. Binary operators and Boolean connectives evaluate both
operands from left to right. Assignment releases after evaluating its RHS.
A test can thus contain multiple separate accesses.

`While.Fragment` translates loop-free control to the typed combinators
given interpretations for leaves and merge. The translation uses product
matching for state passing. Its equality theorem concerns denotations.
Iteration uses the countable union of finite guard bounds, with the last
guard false. The least-fixed-point theorem uses trace inclusion, without
assuming monad laws. The polling example proves a possible result of 2.
Its approximants bound the number of polls, and the induction constructs
witnesses using stale reads before a successful acquire. This does not show
that every run terminates, that a scheduler is fair or that updates must
eventually propagate.

The finite inference rules have no bound on loop iterations. The agreement
theorem holds on every open trace in each profile. It relates two
denotational presentations, both using least valid rewrite closure after
composition. It does not compare with an independent scheduler or
establish the interrupted-execution lemma.

## Related interfaces

[Brookes](../Brookes/Defs.lean) provides generic transitions, shuffle and
SC stutter/mumble deductions. [MemInterface V2](../../Machine/MemInterface/V2/Free/Thms.lean)
proves initiality for the free request interpreter. The [x86 lattice](../../X86/MemoryModel/Lattice/Thms.lean)
compares finite complete candidate graphs with axiomatic RA. None of these
results by itself identifies the interval model or proves contextual adequacy.

## Reproduce

From the repository root with its pinned toolchain and dependencies:

```sh
make check CHECK_TARGETS='+Silmaril.Semantics.BrookesRA.Derivation.Tests'
git ls-files "Silmaril/*BrookesRA/*.lean" | sed "s|/|.|g;s|.lean$||" | \
  xargs -I% env SILMARIL_REPLAY_MODULE=% lake env lean tools/compiler-explorer/Replay.lean
```
