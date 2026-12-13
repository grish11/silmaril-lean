# The Leaky Semicolon

Import [`Silmaril.Semantics.PwT.Denotation.Thms`](../../../Silmaril/Semantics/PwT/Denotation/Thms.lean)
for language semantics, well-formedness and both skip identities. The lighter
[`Silmaril.Semantics.PwT.Thms`](../../../Silmaril/Semantics/PwT/Thms.lean)
exposes formulas and transformers without a pomset dependency. Each has a
corresponding `Defs` header. The namespace is `Silmaril.Semantics.PwT`.
**The sequential builder, semantic associativity and conditional closure remain open.**

```sh
lake build --wfail +Silmaril.Semantics.PwT.Denotation.Thms \
  +Silmaril.Proofs.Semantics.PwT.Regression +Silmaril.Proofs.Semantics.PwT.DenotationExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DenotationExamples
```

## Sources and interpretation

* Jeffrey, Riely, Batty, Cooksey, Kaysin and Podkopaev, *The Leaky Semicolon:
  Compositional Semantic Dependencies for Relaxed-Memory Concurrency*, POPL
  2022. Numbering here follows the [artifact evaluation draft][pdf].
  Its Git LFS object has 645719 bytes and SHA-256
  `05acd75b22a712bf67c42f210e913890915eb659925f239db8924fe5c9f6bb24`.
* [Coq sources][src] at `db71212434a3d661a882c150458b4337ed68589e`,
  Git tree of `src` `e9d0463aff5684f4d532bafc842c16fec37d70af`.
  The [artifact guide][guide] reports excluded middle, dependent functional
  extensionality and constructive definite description for the main results.
  The Lean proofs stand independently. There is no proof of translation
  between proof assistants.
* [IMM 1.4 events][imm] supply label variants and mode tests.
  [MIT notices](../../../NOTICES/PwT/) cover the adaptations from both projects.
  The [submodule][tool] is the OCaml litmus evaluator PwTer. It contains
  fixtures and an RC11 implementation. No typesetting source for the draft
  was found in either pinned tree. Building this API requires none of these
  upstream tools.

Coq determines the rules here. The draft's Fig. 1 and its later refinements
describe multiple semantics. In particular, the literal-location READ/WRITE
records cite Def. 9.4. Def. 9.6 adds computed addresses. The README's
reference to 9.6 does not establish that those addresses were mechanized.

## Coverage by source file

“Port” counts a corresponding Lean declaration, allowing representation
changes. “Via” counts an identified specialization, projection or library
operation. “Part” counts a component only. “Open” means no correspondence
claimed. Counts include named definitions, inductives, records, lemmas,
morphisms and relation registrations. Constructors and fields are counted
with the enclosing declaration. Tactics, hints and notation are excluded.
**Every source declaration outside the mappings below is open**, including
auxiliary lemmas whose statements may be readily derivable.

| Coq file | Port | Via | Part | Open | Lean correspondence |
|---|---:|---:|---:|---:|---|
| Events | 3 | 2 | 0 | 0 | `tid_init`, `Event.t`, `fresh` → `initThread`, `Event`, `Event.fresh`. `eq`, `eq_refl` use Nat Boolean equality and `BEq.rfl`. |
| Action | 19 | 3 | 0 | 0 | [Actions and relations](../../../Silmaril/Semantics/PwT/Action/Defs.lean). The three `same_*'` predicates compare projections. |
| Language | 12 | 3 | 0 | 24 | All of `Stmt`, and `Prog.t` as `Program`. `Expr.t`, `eval`, `used_regs`, `used_eregs`, `subst_reg`, `subst_ereg`, `eval_subst_reg`. Zero event valuation, empty event-register list and `expr_eval_substEReg` at a literal give `eval_ereg0`, `no_eregs`, `eval_subst_ereg_val`. |
| Formula | 26 | 9 | 0 | 180 | All definitions through `used_q`, the four `eval_subst_*` laws (reg, loc, ereg_val, q), and `sat_iff`. Specializations below. |
| PredTransformer | 14 | 3 | 0 | 0 | All 17 declarations, detailed below. |
| Pomset | 15 | 6 | 2 | 13 | Named models, equivalence, label consistency, well-formedness and completeness. Detailed below. |
| Semantics | 22 | 0 | 0 | 15 | All definitions and statements through `seq_extend`, plus `semantics_more`. Other individual congruences remain open. |
| SeqBuilder | 0 | 0 | 2 | 2 | Three fields of `t` and the two family facts of `partial_wf`. |
| SeqAssoc | 0 | 0 | 0 | 3 | Both inclusions and `seq_assoc` open. |
| SeqSkipId | 4 | 0 | 0 | 0 | `seq_init_pomset_{r,l}` → `seq_init_{right,left}`. Both `skip_seq_id_*` under their original names. |
| IfClosure | 0 | 0 | 0 | 1 | `if_closure` open. |
| AuxDef | 0 | 1 | 0 | 27 | `lset` via list membership. |
| AuxRel | 0 | 0 | 1 | 244 | `prefix` on a singleton is inlined in `seqPre`. |
| **Total** | **115** | **27** | **5** | **509** | **656 named declarations** |

### Data and logic

[Expressions and formulas](../../../Silmaril/Semantics/PwT/Formula/Defs.lean)
use natural event IDs and values, positive register, location and thread IDs,
and four independent total valuation functions. `eqEE`, `eqLE`, `q`, `neg`,
`disj`, `ff` are primitive. Equivalence is pointwise iff, satisfiability
has a witness, and entailment ranges over **all** worlds.
[Evaluation theorems](../../../Silmaril/Semantics/PwT/Formula/Thms.lean)
identify substitution with evaluating in an updated world. Replacements are
evaluated in the original world. Event/value lists fold from the right.

The nine Formula specializations are `eval_conj_list` via `holds_conjList`,
`entails_resp_subst_{loc,reg,ereg_val}` and `subst_{reg,ereg_val}_mori`
via `IsPT.mono`, and `subst_{loc,reg,ereg_val}_more` via `pt_respects`.
The two dependency-set definitions, support lemmas, remaining congruences
and list-substitution laws are open.

In `Action`, `imm_lbl` and `α` become `label` and `thread`.
`def_action`, `mod'`, `loc'`, `val'`, `is_sc'` become `defaultAction`,
`mode`, `loc`, `val`, `isSC`. The three kind tests are `isWrite`,
`isRead`, `isFence`. Relations use Bool, read as equality to true.
`mode_ge` uses `Mode.le`. Both `is_mode_ge` and `is_mode_le` use
`atLeast` in the **same direction**. Both release tests use `isRelease`.
`matches`, `blocks`, `overlaps`, `coh_delays`, `sync_delays` become
`matchesRead`, `blocks`, `overlaps`, `cohDelays`, `syncDelays`.
Coq compares optional locations even on fences, includes SC pairs in
coherence, and tests acqRel for release writes and for delaying reads.
Keep these tests separate from draft Def. 4.1 and C order classification.

### Transformer statements

Write ≃ for equivalence, ⊨ for entailment. T and U in the closure laws
satisfy `IsPT`. All formulas are arbitrary unless a premise is shown.

| Coq | Lean | Contract |
|---|---|---|
| `predTransformer` | `IsPT` | Preserves binary ∧ and ∨ up to ≃ and is monotone for ⊨. No bound preservation. |
| `pt_more` | `pt_respects` | p ≃ q implies T p ≃ T q. |
| `pt_ext`, `pt_equiv` | same names | Pointwise equivalent functions have the same PT property, forward or iff. |
| `pt_f_subst_loc`, `pt_f_subst_reg` | `pt_substLoc`, `pt_substReg` | Substitution by any expression is a PT. |
| `pt_compose` | `pt_comp` | T ∘ U is a PT. |
| `pt_conj_f_l`, `pt_conj_f_r`, `pt_disj` | `pt_conj_left`, `pt_conj_right`, `pt_disj` at `pt_id` | Fixed left/right conjunct or fixed left disjunct. |
| `impl_preserves_pt`, `conj_l_preserves_pt`, `conj_r_preserves_pt` | `pt_impl`, `pt_conj_left`, `pt_conj_right` | Apply a fixed implication antecedent or conjunct to T's output. |
| `pt_taut_impl_impl` | same name | If T a is tautological then T ((a ⇒ b) ⇒ c) ≃ T (b ⇒ c). |
| `pt_split_world` | `pt_split` | If g ⇒ T p and ¬g ⇒ T p each define a PT in p, T is a PT. |
| `pt_conj_impl` | same name | (a ⇒ T p) ∧ (b ⇒ U p) defines a PT if a ∧ b is unsatisfiable. |
| `conj_list_pt` | `pt_guarded` | For lawful members, ∧ᵢ(gᵢ ⇒ Tᵢ p) defines a PT if satisfiable gᵢ ∧ gⱼ implies i = j for listed indices. Repetition is allowed. |

### Semantic components and additional Lean results

* R4 partitions the event list by D. For each enabled guard gₑ require
  `(Qx ⇒ allowed) ⇒ p[sₑ/r]`. For a dependent read, `allowed` is
  `vₑ = sₑ`. Otherwise it also admits `x = sₑ`. With no enabled guard
  require `p[s/r]`. `holds_readPT` proves this valuation interpretation.
  `readPT` takes a decision procedure for D, which may be supplied classically.
* `pt_read` uses R1 (exclusive guards) at fixed s. `readPT_mono` needs
  only C ∩ E ⊆ D, yielding τᶜ p ⊨ τᴰ p. `family_read` combines these
  results for a family agreeing with R4 at fixed s. The actual Coq record
  requires agreement **for every s**. `readPT_fallback` proves independence
  of s if the guards cover all worlds. `readPT_empty_impossible` rules out
  agreement for an empty list because a world may give registers 1 and 2 different
  values. The draft instead puts universal quantification inside the fallback
  formula in Defs. 9.1/9.4, and uses identity in Fig. 1.
* W4 is substitution of the location followed by substitution of Q by
  κ(E), the disjunction of preconditions. `pt_write` accepts any Q
  replacement. I4 uses `choose`, lawful by `pt_choose`.
* S3 uses the full left support for a right read (§4.7). For other right
  labels it uses exactly the strict predecessors in the result. Shared
  events disjoin the left precondition with the transformed right one.
  Left-only events retain their precondition. Absent events get truth.
  `seqPre_mono` needs a lawful left family and inclusion of predecessor
  edges at that event from the left support. More edges weaken the formula.
* S4 composes families at the same D. `family_seq` proves lawfulness over
  the union. S5 is ✓₁ ∧ τ₁ᴱ¹(✓₂). `seqTerm_assoc` proves equivalence of
  the two bracketings for lawful first and second families and arbitrary
  termination formulas. No claim about rebracketing the event orders follows.

These standalone component theorems, valuation updates, reflection lemmas,
`lt_fresh`, `pt_local`, `pt_update`, identity, constant and Q/event
substitution transformer laws are Lean additions. The
[client tests](../../../Silmaril/Proofs/Semantics/PwT/Regression.lean)
distinguish the R4 branches at a world. That world need not be label-consistent.

## Named models and semantics

[Model](../../../Silmaril/Semantics/PwT/Model/Defs.lean) stores a public
[`Pomset Action`](../../../Silmaril/Semantics/Pomset/Defs.lean) and a
bijection from the subtype of listed event IDs to its carrier. This enforces
strictness, support of the order and default labels outside the support.
Coq's raw `pomset` can violate these constraints. `Model.ofNamed` restricts
a strict order and total labels to the support. `ofNamed_dep` and
`ofNamed_label` give exact recovery for supported relations and defaulted
labels. Duplicates remain in the list used for folds.

`core_finite` supplies evidence for an optional finite-pomset wrapper.
`equivalent_coreIso` transports names, order and labels. Core isomorphism
alone forgets preconditions, transformer indices and termination.
Neither `Pomset.concat` nor `Pomset.seq` implements the shared names and
selective dependencies of PwT. A strict predecessor set excludes the chosen
event. A finite down-closed prefix containing it is a different object. No
additional core operations are required.

| Pomset.v | [Lean correspondence](../../../Silmaril/Semantics/PwT/Model/Thms.lean) |
|---|---|
| `events_set`, `pomset_equiv`, `pomset_equiv_{reflexive,symmetric,transitive}` | `Model.support`, `Model.Equivalent`, `equivalent_{refl,symm,trans}` |
| `θ`, `lconsistent`, `pomset_equiv_lset_θ`, `generalized_lconsistent_more` | `Model.theta`, `Model.Consistent`, `equivalent_theta`, `consistent_equiv`. `theta_func_list` specialized to models as `theta_functional`. |
| `wf`, `wf_more`, `complete` | `Model.WF`, `wf_equiv`, `Model.Complete` |
| `init_pomset`, `wf_init_pomset`, `local_initialized_pomset` | `Model.init`, `init_wf`, `Model.localInit` (false termination) |
| Six specializations | `events_set_more` by projection, `pomset_equiv_pt` by `pt_equiv`, `lconsistent_more` by `consistent_equiv`, `wf_pt_family_{subset,equiv,equiv_on_E}` by `IsFamily.mono` and `family_agree`. |

`consistent_iff` proves that substitution by the list θ of load values is
satisfiable exactly when some world agreeing with every such label satisfies
the original formula (Def. A.1). `Model.WF` adds reflection of this
consistency, commutation with external event-value substitution,
✓ ⊨ τᴱ tt and true off-support preconditions. Draft M3a instead uses ff.
Completeness adds tautological termination and on-support preconditions.

The [statement rules](../../../Silmaril/Semantics/PwT/Denotation/Defs.lean)
are `Skip`, `Assign` (LETT), `Fence`, `Read`, `Write`, `Par`, `Branch`
(IFF) and `Seq`. `Union` requires exact order restrictions.
`LabelUnion` enforces agreement even on shared names. `AtMostOne` counts
distinct names. `ifPre`, `readPre` and `writePre` correspond to the
respective κ definitions. `Denotes`, `seqExtend`, `dep_union` and
`skip_init` complete the statement interface.

* PAR requires disjointness, keeps the right transformer and interprets both
  children at the same α. IF tests the expression for nonzero.
* READ requires κ ⊨ Q on support, without equating κ to g ∧ Q. Guards
  mention no event registers. R5 returns κ(E) only when acquire ≤ mode
  **and** E is empty, otherwise tt. By R4, `read_nonempty` rules out the
  first case, so `read_terminates` holds even for acquiring loads.
  `read_incomplete` uses an outer world with Q false. This concerns a bare
  read, before composition. Draft Def. 9.4 requires κ(E) for all acquiring
  reads.
* WRITE requires exclusive κ, κ ⊨ M = v on support, invariance of κ under
  event-value substitution, no event registers in M and satisfiable M = v
  on support.

`denotes_wf` proves `Denotes α s P → P.WF` for every statement, without
a global event-register restriction. Compound constructors require a
well-formed result, as in Coq. For primitive statements the logical fields
are derived. `denotes_equiv` proves membership is invariant under
`Model.Equivalent`. It yields both directions of
`Denotes α (.seq s .skip) P ↔ Denotes α s P` and the left identity, keeping
P fixed. The [client examples](../../../Silmaril/Proofs/Semantics/PwT/DenotationExamples.lean)
construct an acquiring load with a repeated ID and exercise both identities.

## Remaining development in dependency order

1. **Builder and semantic laws.** Append the original lists, prefer left
   labels on overlap and restrict the supplied result order. Under the two
   interpretations and equal labels on overlap, prove `props` and
   `partial_wf`. Prove both inclusions of Lemma 4.5b at the same result P
   and the inclusion in Lemma 4.6e for any expression and three statements.
   `IfClosure.v` claims no converse.
2. **Examples and separate paper profiles.** Prove actual membership and
   exclusion results for repeated writes (§4.4), direct and conditional
   dependencies (§4.5), merged reads (§9.1), and the empty-read discrepancy.
   State the initialization and completeness conventions for each. Keep the
   original Fig. 1 and refinements distinct. Lemma 4.6c,d,f,g, reverse
   inclusions and augmentation (4.7) need separate proofs. RF/fulfillment
   (5.1–5.3), phantom events and extraction (7.1–7.4), RMWs (9.2–9.3),
   computed addresses (9.5–9.6), downsets and alternative Q/termination
   rules (App. A), Arm lowering, LDRF-SC and further examples (Apps. B–D)
   have no corresponding developments in these Coq files. Test selected
   [PwTer fixtures][fixtures] only against the profile they exercise.
   A bounded litmus outcome alone gives no universal exclusion theorem.

## Boundaries with other APIs

**Traces.** [ConcurrentTrace](concurrent-traces.md) quotients words by
independent swaps. [OccurrencePoset.ofWord](../../../Silmaril/Semantics/ConcurrentTrace/Occurrences/Defs.lean)
uses `Fin word.length` and the transitive closure of earlier dependent
pairs. `equivalent_iso` transports this order. Different-thread events
swap even on the same location. Same-thread pairs are ordered even when
PwT has no dependency. A finite comparison would check a bijection
preserving labels and reflecting and preserving order for a *specified*
word. Transport of κ, event-register names, index sets and ✓ needs separate
proof. A quotient interpretation via `lift` requires commutation for
every independent pair. An operational reading further needs a step
relation with initial states, returned values, final observations, and
a simulation preserving enabledness and outcomes of swaps. Order isomorphism
alone gives no such simulation.

**Checked Cerberus interfaces.**
[OrdinaryCompletion](../../../Silmaril/Cerberus/Bmc/ConcreteRC11/V2/Thms.lean)
classifies **one** successful typed V2 command supplied with an ordinary-access
test, order, fence projection and thread tag. The gate must exclude RMW
halves where necessary. A reply of the success type carries no proof that a
machine took the step. The proved Form and CAT membership facts derive no
address, value, guard or edge.

For a given Preexec and valuation, take n = length of its ID list.
[`checkPreexec_iff`](../../../Silmaril/Cerberus/Bmc/BaseWitness/Thms.lean)
characterizes the witness check on `Fin n`. Each active read selects an
active write at the supplied directional same-location test and passes
the supplied value check (including the unspecified case). Distinct active
same-location writes have distinct clocks. All initial clocks are zero and
all others positive. Selectors are in range by type. Integer clocks have
no fixed upper bound. With partition agreement,
[`run_of_checks`](../compilers/cerberus-bmc-concrete-rc11.md) passes the
full environment to the pinned CAT program. Check consistency and UB
separately. Hidden initial vertices may affect the result.
[FiniteValuations](../compilers/cerberus-bmc-finite-valuations.md) covers
the supplied list of valuations or all 2ᵏ assignments to k Boolean keys.
Script satisfiability corresponds to a listed valuation and passing ordinary
checks. A consistent report can still have UB. No bound on arbitrary C
programs or PwT worlds follows.

**Proposed finite comparison.** Start with a fixed loop-free program,
explicit initial writes, scalar fixed locations, specified natural values
in a declared range, and a bound n on *unmerged* occurrences. Reject
unsupported commands, modes, sizes, tags and aliasing. Require a derivation
of PwT membership and completeness, a §7 extraction witness or an
explicit unmerged restriction, and a bijection to the active candidate
with a separate initial partition. Check label, thread, value, guard and
program-order correspondence and supply RF/co witnesses. Guard activity at
one valuation does not prove κ tautological. Validate entailments over all
worlds, or prove a finite reduction for the supported predicates. Without
that proof, any exhaustive result applies only to the declared domains.
Return the conjunction of independently checked PwT and CAT judgments on
the mapped observation.

[PwTer][rc11] checks acyclicity of **dep ∪ rf** and passes an empty RMW
relation. [Cerberus CAT](../../../Silmaril/Cerberus/Bmc/Cat/RC11/Defs.lean)
checks active **sb ∪ rf**, with sb including program order and initial
edges. Keep the two verdicts distinct. A source or machine refinement
would additionally require operational realization of the command sequence,
proof of guard/value and structural edge generation, and a predicate
semantics relating state updates and read choices to indexed τ. No bridge
from PwT to traces, SPARC TSO, V2 or RC11 is proved here.

[pdf]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/paper.pdf
[src]: https://github.com/weakmemory/pwt/tree/db71212434a3d661a882c150458b4337ed68589e/src
[guide]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/ARTIFACT.md
[imm]: https://github.com/weakmemory/imm/blob/b2c6474c96f30808fbf06b65729eabba4db0d9d4/src/basic/Events.v
[tool]: https://github.com/graymalkin/pomsets-with-predicate-transformers/tree/dcbb847df3e6d54363aadd536d3e5a7a534d6c9d
[fixtures]: https://github.com/graymalkin/pomsets-with-predicate-transformers/tree/dcbb847df3e6d54363aadd536d3e5a7a534d6c9d/data/tests
[rc11]: https://github.com/graymalkin/pomsets-with-predicate-transformers/blob/dcbb847df3e6d54363aadd536d3e5a7a534d6c9d/src/rc11.ml#L81-L94
