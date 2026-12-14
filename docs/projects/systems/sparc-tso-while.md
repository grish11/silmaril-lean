# The SPARC TSO while language

Ryan Kavanagh and Stephen Brookes, [*A Denotational Semantics for SPARC
TSO*](https://doi.org/10.23638/LMCS-15(2:10)2019), LMCS 15(2), article 10
(2019). Line numbers below refer to `ms.tex` from
[arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4).

| Artifact | SHA-256 |
| --- | --- |
| [Source archive](https://arxiv.org/src/1711.00931v4) | `08a59a1535434b2432e211e411a96a15bae7f5c0a374a76df73d1f2d2a79d2c6` |
| Extracted `ms.tex` | `22f790a887172f579a3470f131ba19b3288525fa0bbc2532ebffa98367c56000` |
| [PDF](https://arxiv.org/pdf/1711.00931v4) | `d48f16995ae14c063e7fb566d0837eddeb2b51999ddd11dd4f4b535a4cb28b00` |

## Quoting a program

```lean
module
import Silmaril.Semantics.SparcTso.Quotation.Defs
open Silmaril.Semantics.SparcTso
open scoped Silmaril.Semantics.While

def spin (y : String) : Cmd String Int :=
  while%[loc(y) := 1 ∥ while loc(y) = 0 do { skip }]

def publish (x flag : String) : FCmd String UInt8 :=
  while%[loc(x) := 255; fence; loc(flag) := 1]
```

`spin` is the §3.6 example (line 970). `Int` instantiates the paper's
unbounded integers. `UInt8` is a separate, wrapping byte instance.
[WHILE quotation](while-quotation.md) uses the expected command type
to select the [SPARC builders][quote]. A bare `y` here means the string
`"y"`. Use `loc(y)` to read or write the location supplied by the caller.
`val(t)` inserts a value and `‹t›`
splices a typed subtree. `bin(f, a, b)`, `rel(r, a, b)` and
`conn(g, a, b)` admit other total operators. Negation binds below
comparisons. Sequence binds more tightly than parallel, both associate
right, and braces delimit branch and loop bodies.

## Source coverage checklist

| Checked layer | v4 section and lines | Lean interface |
| --- | --- | --- |
| ✓ Integers, reads, addition, multiplication and other binary operators | §3.1, 328–329 | [`VExp.val/var/bin`][po] |
| ✓ Boolean literals, negation, equality, less-than, disjunction, conjunction and other operators | §3.1, 330 | [`BExp.lit/not/rel/conn`][po] |
| ✓ Skip, assignment, sequence, parallel, conditional, while and programs `p ::= c` | §3.1, 331–332 | [`Cmd.skip/assign/seq/par/ite/whileDo`][po]. Program closure is a semantic condition on the same tree. |
| ✓ Program order, guard selection and all loop unrollings | §3.2, 340–397 | [`ppo`, `ppoAt`, `unrollPo`, `unrollOmegaPo`][po] |
| ✓ Enqueue, newest pending read, fork/join, guard and buffer threading, prefix flushes and program closure | §3.3, 449–532, 559 | [`pb`, `pt`, `ptso`, `unrollTso`, `unrollOmegaTso`][buf] |
| ✓ Finite observations by linearisation and empty-buffer footprints | §3.4, 892–899 | [`Lin`, `zeroFp`, `Exec`, `Cmd.exec`][exec] |
| ✓ Fence at any command position | §3.5, 938–946 | [`FCmd`][fence], [`FCmd.exec`][exec]. There is no printed fence PO rule. |
| ✓ Finite and infinite chains of executions, projection | §3.6, 956–983 | [`TsoPhasedFrom`, `TsoPhasedSeq`][exec], [`Phased.proj`][phases], [program observations][obs] |

[The existing pomset and SPARC modules](sparc-tso-pomsets.md) supply these
denotations. Operators carry their mathematical functions. There is no
implicit read-modify-write, short circuit, or separate load command.

* Constants produce a single skip event δ. Variable occurrences choose
  values independently in PO. Binary operands compose in parallel.
  [`evalPo`][eval] computes the pomset and value given a tree of read
  choices. [`ppo_eq_range`][laws] proves exact coverage for **both**
  expression sorts. A snapshot supplies one possible choice tree.
* In TSO a pending read forwards the newest matching write. With no such
  write, the value is unconstrained until execution. Fork/join flushes
  first and requires both results to have empty buffers. As directed by
  §3.3, the analogous Boolean binary clauses use the same rule. Negation
  preserves its operand's events and uses the basic buffered clause.
  Assignment evaluates the RHS before enqueueing. `pt` allows prefix
  flushes around the basic clauses. `ptso` closes both buffer endpoints.
* A finite unrolling ends with the false guard. The ω case composes
  countably many true-guard/body pairs, threading buffers and returning
  the specified empty buffer. [`Pomset.seq` and `omegaSeq`][pom] discard
  successors of infinite components. The denotation has no fuel bound.
  [`CmdEquivSkip.while_unfold`][cmdlaws] uses finite δ-deletion as well
  as isomorphism. Finite `Exec` requires a finite initial partial state
  and empty buffers in the footstep. To restrict the entire initial
  state to empty buffers, require `BState.Zeta` separately.

## Observing a quoted loop

Import [`Observation.Thms`][obsthms]. For a program `p` of either command
type and a state `σ`, use [`Phased.executionsFrom p.ptso σ`][obs] for
the literal coinductive reading, or `Phased.chainsFrom p.ptso σ` for
the sequence reading. Both require the projection to be isomorphic to
a member of the **program's** denotation. Taking the union over initial
states and using `{P}` for the denotation gives the corresponding
reading of the paper's execution pomsets of `P` (lines 964–966).

[These consequences][obsthms] connect the existing clauses.

* `exec_iff_single` identifies finite execution endpoints with single-phase
  observations. `FCmd.ofCmd_ptso` and `FCmd.ofCmd_exec` preserve the
  observations of embedded commands.
* `finite_pt_while_iff` characterises finite loop pomsets at arbitrary
  buffer endpoints, including outer flushes. It uses
  [`not_finite_unrollOmegaTso`][unbuf]. A finite **number** of unfoldings
  alone does not imply a finite pomset if the body can diverge.
* `while_stream` constructs a chain from an ω-unrolling whose guard/body
  pairs admit finite executions with matching endpoints. This is a
  sufficient condition. Arbitrary phases need not follow iteration
  boundaries. Both loop rules cover `Cmd` and `FCmd`.
* [Quoted examples][obstests] include `while false` with a divergent
  body and `while true do skip`. The latter has no finite execution
  and has an infinite chain from every finite state.
* For `spin` above, `Cmd.par_while_infinite` gives an infinite member
  of the TSO denotation. Every sequence observation has finite projection.
  In fact `Cmd.par_chainsFrom_subsingleton` bounds **every** top-level
  §3.1 parallel program to at most one phase. Each side is nonempty.
  Events on opposite sides are incomparable, whereas distinct phases
  order all their events. This structural restriction explains the
  §3.6 example under the sequence reading, without any claim about
  hardware fairness or the literal greatest fixed point.

For a finite observable **order**, see [`Schedule.Observed`][order].
[`soundness_exec`][sound] gives a linearisation with a TSO-consistent
candidate order on the unbuffered pomset from the execution's initial
global state. This is a §4.1 result for `Cmd`.

## Verification and limits

```sh
lake --wfail build +Silmaril.Semantics.SparcTso.Quotation.Tests +Silmaril.Semantics.SparcTso.Observation.Tests
```

[Tests][tests] check constructor equalities, hygiene, rejected terms,
executable byte arithmetic, repeated reads, eager conjunction, §3.3
forwarding, fences, and the Dekker and Peterson syntax.
[`dekker_program_no_violation`][litmus] applies directly to the quoted
Dekker tree. The printed binary-test flush precludes both flags becoming
one from zero. The separately displayed failing pomset does execute
([`dekker_exec`][exthms]). The [non-flushing variant](sparc-tso-executions.md)
is a different semantics. IRIW and Peterson exclusions in [Litmus][litmus]
are for the displayed pomsets. No full Peterson program theorem is inferred.

See the [paper theorem inventory](sparc-tso-pomsets.md#coverage-and-dependencies)
and [soundness assumptions](sparc-tso-soundness.md). In particular, §4
soundness is for finite executions, unconditional infinite balancing fails,
and corrected completeness remains open. The §3.6 sequence reading satisfies
the termination axiom. The literal greatest fixed point admits counterexamples.
No general adequacy to a FIFO machine, x86, or another language follows.

## Candidate adapter to PwT

Start with constants, location reads and matching total operators on
`UInt8`. [`snapshot_rename`][laws] for both sorts transports the entire
PO result by relabelling events and pulling back the valuation. Then use
[`Cmd.rename`][eval] on assignment targets and sequences. Prove evaluation
commutation on the common operators before proving preservation of sequential
state updates. Snapshot renaming itself needs no injectivity. For memory
comparison require an injective renaming on the touched domain, matching
initialised cells, and no interfering writes during evaluation.

For a first comparison restrict to finite single-thread runs, atomic RHSs,
empty initial buffers and immediate flush after each store. Compare final
global cells, hiding δ and enqueue events. The existing
[`scRun_mem_exec`][sc] gives one direction on `SeqChain` and a finite domain
covering the touched locations. Compound expressions, delayed flushes,
interference and the reverse inclusion need separate proofs. No PwT adapter
or institution law is assumed here.

[quote]: ../../../Silmaril/Semantics/SparcTso/Quotation/Defs.lean
[tests]: ../../../Silmaril/Semantics/SparcTso/Quotation/Tests.lean
[eval]: ../../../Silmaril/Semantics/SparcTso/Evaluation/Defs.lean
[laws]: ../../../Silmaril/Semantics/SparcTso/Evaluation/Thms.lean
[po]: ../../../Silmaril/Semantics/SparcTso/ProgramOrder/Defs.lean
[buf]: ../../../Silmaril/Semantics/SparcTso/Buffered/Defs.lean
[fence]: ../../../Silmaril/Semantics/SparcTso/Fence/Defs.lean
[exec]: ../../../Silmaril/Semantics/SparcTso/Execution/Defs.lean
[exthms]: ../../../Silmaril/Semantics/SparcTso/Execution/Thms.lean
[litmus]: ../../../Silmaril/Semantics/SparcTso/Litmus/Thms.lean
[phases]: ../../../Silmaril/Semantics/SparcTso/Phased/Defs.lean
[pom]: ../../../Silmaril/Semantics/Pomset/Defs.lean
[cmdlaws]: ../../../Silmaril/Semantics/SparcTso/Laws/Thms.lean
[sc]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/Exec/Thms.lean
[obs]: ../../../Silmaril/Semantics/SparcTso/Observation/Defs.lean
[obsthms]: ../../../Silmaril/Semantics/SparcTso/Observation/Thms.lean
[obstests]: ../../../Silmaril/Semantics/SparcTso/Observation/Tests.lean
[unbuf]: ../../../Silmaril/Semantics/SparcTso/Unbuffer/Thms.lean
[order]: ../../../Silmaril/Semantics/SparcTso/Schedule/Defs.lean
[sound]: ../../../Silmaril/Semantics/SparcTso/Soundness/Thms.lean
