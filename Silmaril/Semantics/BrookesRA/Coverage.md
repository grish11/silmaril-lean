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
| §§7.1–2 | Higher-order value domains, countable closed trace sets, nonempty chronicles, local vs. environment messages, return, bind, shuffle with memory-relative infimum, store and partial modifiers (load, XCHG, FAA, CAS) | [Frames, validity, singleton observations](Trace/Defs.lean) and the infimum predicate defined. [Operators](Denotation/Defs.lean) and [carrier](Carrier/Defs.lean) defined. [Countability equivalence](Carrier/Thms.lean) proved even for higher-order return types. [Infimum](Infimum/Thms.lean) proves existence and uniqueness under the conditions below. |
| §§7.3–5, Tables 1–2 | Null, generating (loosen, expel, condense), concrete (also stutter, mumble, forward, rewind), abstract (also tighten, absorb, dilute) | [Defined](Closure/Defs.lean). [Proved](Closure/Thms.lean) pull monotonicity (7.6), validity, least closure, monotonicity, idempotence, null and concrete-to-abstract inclusion on common seeds. |
| §§7–8.1, Apps. A/F | Substitution, monotonicity, generating closure, monad laws for concrete and abstract, castling, deferral and retroactive closure | [Proved](Denotation/Thms.lean) monotonicity (7.4) and visible read-only acquire via rewind. [ForkClosure](ForkClosure/Thms.lean) refutes the printed parallel equality (7.5) and proves equality after generating closure of the null output. [Profile](Profile/Thms.lean) refutes both unit laws for N and G. Positive monad laws (7.7–8), substitution (7.1), the remaining clauses of 7.5, castling (8.3), deferral (8.5) and retroactive closure (8.7) are open. |
| §§8.2–4, Apps. B–D | Context congruence, directional compositionality, operational soundness, concrete interrupted traces, abstract single-transition evaluation, directional adequacy | [Ground](Ground/Thms.lean) proves singleton bind and one fork schedule for C/A. [Publication](Publication/Thms.lean) uses pre-evaluated constants. [Expanded](Expanded/Thms.lean) proves both published and stale observations for the Fig. 4 term. General results open. |
| §8.5, Table 3, App. E | Generalized sequencing, sequencing, symmetric monoidal laws, irrelevant read introduction/elimination, atomic store, write-read deorder and derived reorder, RMW expansion, RMW-RMW, write-RMW, write-write and RMW-write elimination | Open |
| WHILE extension | Finite terminating iterations, shared source interpretation | [Defined](While/Defs.lean) on the common parallel syntax and expression trees. [Proved](While/Thms.lean) sequential embedding, loop-free control agreement for fixed handlers, unfolding and leastness. [Polling](Polling/Thms.lean) checks a concurrent writer, polling loop, CAS and post-join load. |
| Finite WHILE rules | Independent input, trace and result relation on parallel commands | [Rules](Derivation/Defs.lean) and [proofs](Derivation/Thms.lean) of exact agreement and refinement under replacement of atoms and guards. [Checked polling derivation](Derivation/Tests.lean). |
| Profile comparison | Concrete to abstract RA | [Proved](Profile/Thms.lean) inclusion for all shared parallel WHILE programs under pointwise inclusion for extension leaves. [Tests](Profile/Tests.lean) specialize to CAS and a neutrality counterexample. |
| Graph comparison | x86 publication candidates | [Proved](../../X86/BrookesRA/Publication/Thms.lean) well-formedness, RA consistency and simultaneous realization of the read and coherence-last byte for both reads-from choices. |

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

## Literal values and CBV terms

Figure 4 defines a label as a variant applied to the empty tuple.
[Expanded](Expanded/Defs.lean) interprets the closed term
`(ℓ := v) ∥ ℓ?` with one location and 256 byte labels. Each occurrence
evaluates the nullary tuple and then returns the tagged payload. The
label indices are identified with the sole location and a `UInt8` at
the memory operation. The load also evaluates its empty RMW argument
tuple. [Publication](Publication/Defs.lean) instead returns already
decoded constants while retaining the operand binds and the RMW tuple.

[The proofs](Expanded/Thms.lean) distinguish three interpretations.
In N and G, `race_lengths` gives the following lengths for accepted
words. Length counts trace transitions and does not measure machine steps.

| Interpretation | Writer | Reader | Fork |
| --- | ---: | ---: | ---: |
| Primitive store and load | 1 | 1 | 2 |
| Returned constants in `Publication.race` | 3 | 3 | 6 |
| Fig. 4 labels in `Expanded.race` | 5 | 4 | 9 |

In those profiles, `literal_ne_return` distinguishes the label term
from returning its value whenever an initial state exists. In C and A,
`literal_hits` uses mumbling to construct a valid idle singleton.
`replace_literal` then replays only rewrites permitted by that same
profile. `publication_included` lifts the constant shortcut into the
expanded fork on every open trace. Thus `published` and `stale` realize
both terminal pairs with the same final memory and joined view. No
reverse inclusion, general value/term equality or unit law is used.

## Infimum and profile boundaries

[Infimum](Infimum/Thms.lean) proves that the memory-relative infimum
exists uniquely whenever the child views have any downward common lower
bound. Two downward views into the same well-formed memory always do.
For children opening in different memories, shuffle and memory growth
suffice if there are at least two locations. With a single location
a gap can add an earlier message and invalidate this conclusion, because
the graph excludes self-edges (§6.2). [Tests](Infimum/Tests.lean) cover
this exception to Proposition 6.7(2) and the pointwise-minimum failure
in Example 7.3. The fork rule requires an actual infimum witness. In
our one-byte examples both children start at the same view, which is
already downward in the opening memory.

For arbitrary generating-closed operands held fixed across the two models,
[`ForkClosure.saturate_null_parallel`](ForkClosure/Thms.lean) proves
`(P |||ᴺ Q)ᵍ = P |||ᴳ Q` on all frames and results. The exponent denotes
generating closure of the output. [Proposition 7.5, p. 30](https://www.cs.tau.ac.il/~orilahav/papers/toplas25.pdf#page=30)
omits it. `null_subset` proves inclusion without it. `strict_subset`
and the [Unit regressions](ForkClosure/Tests.lean) show why equality can fail.
In `unit_witness` both operands are the same countable, generating-closed
set over two locations and byte values. [Loosen](https://www.cs.tau.ac.il/~orilahav/papers/toplas25.pdf#page=31)
raises the opening infimum from (0,0) to (1,0) while preserving the
two-transition fork's entry (0,0). Every possible child entry still
dominates (1,0). `unit_saturation` recovers that valid trace by closing
the null output. [Appendix A, p. 48](https://www.cs.tau.ac.il/~orilahav/papers/toplas25.pdf#page=48)
relies on decomposing a generating fork trace directly as a shuffle.
Justifying that step remains open. The regression does not establish
failure of Lemma 8.5 or adequacy.

In N and G, return has word length one and sequencing two returns can
produce length two. The C and A proofs construct the desired singleton
via mumbling. The latter witnesses do not establish equality of entire
trace sets. No lawful monad instance is assumed. Ground WHILE inclusion
from C to A preserves every open trace and post-join observation when
the extension leaves transfer. This inclusion does not give the reverse
direction or retroactive closure for higher-order programs.

## Observation boundary

A program has a closed ground result. Evaluation asks whether a finite run
can return that value from a specified initial state, hiding the final memory
and view. Contextual refinement quantifies over all closing ground contexts
and initial states. The paper's directional adequacy goes from denotational
inclusion to contextual refinement. Exact interrupted executions concern the
concrete model. Abstract rewrites can change the messages in a trace.
The pending steps for §§8.2–4 are congruence in arbitrary term contexts
(8.9), directional compositionality in closing ground contexts (8.11),
soundness (8.12), the concrete interrupted-trace lemma (8.14), the
abstract evaluation lemma (8.15), and directional adequacy (8.13).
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

`While.Fragment` and `fragment_agrees` concern loop-free control with
fixed semantic atom, guard and merge handlers. Sequencing uses a direct
bind through `Source.matchValue`. Figure 4 let and sequencing additionally
construct a singleton tuple before matching it. WHILE literals return
their values and WHILE variable leaves use primitive loads. This theorem
does not elaborate arbitrary WHILE expressions, pure operators, labels,
joins or sequences into closed λRA syntax. Agreement with their full
CBV expansions would require additional proofs.
Iteration uses the countable union of finite guard bounds, with the last
guard false. The least-fixed-point theorem uses trace inclusion, without
assuming monad laws. In the polling example the successful CAS
returns 1 and writes 2. A fresh load after joining can return 2.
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
compares finite complete candidate graphs with axiomatic RA.
Its `tso_le_ra` gives inclusion and `drf_sc_ra` requires unsplit,
data-race-free candidates. The predicate checks locked atomicity,
per-location coherence, acyclicity of happens-before generated by program
order and reads-from, and its compatibility with communication. It ignores
fences. Neither the SC monad laws nor the free request interpreter's
initiality identifies a monad for this graph predicate.

[The publication comparison](../../X86/BrookesRA/Publication/Defs.lean)
uses `ra_iff_check` after checking closure of happens-before. It converts
the graph's `BitVec 8` boundary to `UInt8` for `readByte` and `finalByte`.
It relates the two choices of read source on one fixed graph shape to
the constant-shortcut ground witnesses for every byte.
`Expanded.publication_included` also admits those traces for the expanded
term in C and A. No claim covers other graph
shapes, all possible source results or arbitrary graph-to-trace
translation.

## Reproduce

From the repository root with its pinned toolchain and dependencies:

```sh
roots="+Silmaril.Semantics.BrookesRA.Profile.Tests +Silmaril.Semantics.BrookesRA.Infimum.Tests"
roots="$roots +Silmaril.Semantics.BrookesRA.ForkClosure.Tests"
roots="$roots +Silmaril.Semantics.BrookesRA.Expanded.Thms"
make check CHECK_TARGETS="$roots +Silmaril.X86.BrookesRA.Publication.Thms"
git ls-files "Silmaril/*BrookesRA/*.lean" | sed "s|/|.|g;s|.lean$||" | \
  xargs -I% env SILMARIL_REPLAY_MODULE=% lake env lean tools/compiler-explorer/Replay.lean
```

To check the fork identity and both regressions on their own, run

```sh
make check CHECK_TARGETS=+Silmaril.Semantics.BrookesRA.ForkClosure.Tests
lake env leanchecker --fresh Silmaril.Semantics.BrookesRA.ForkClosure.Tests
```
