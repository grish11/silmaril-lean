# The Leaky Semicolon

Import [`Silmaril.Semantics.PwT.Sequence.Thms`](../../../Silmaril/Semantics/PwT/Sequence/Thms.lean)
for all three main results of the Coq artifact. **Sequencing associates,
skip is a two-sided identity and a common suffix distributes into both
branches in the inclusion direction.** All three laws preserve the exact
result model.

The separate [finite observation bridge](pwt-observations.md) connects named
schedules to pomset linearizations and machine traces. It proves an exact
three-vertex Cerberus comparison and a stale-read counterexample.

[`Denotation.Thms`](../../../Silmaril/Semantics/PwT/Denotation/Thms.lean)
covers statement membership and well-formedness.
[`Silmaril.Semantics.PwT.Thms`](../../../Silmaril/Semantics/PwT/Thms.lean)
exposes the transformer layer without a pomset dependency.
[`Examples.Thms`](../../../Silmaril/Semantics/PwT/Examples/Thms.lean)
adds the repeated-write example. Each has a corresponding `Defs` header.
The namespace is `Silmaril.Semantics.PwT`.

Import [`Builder.Thms`](../../../Silmaril/Semantics/PwT/Builder/Thms.lean)
for arbitrary sequential proposals and `denotes_seq_iff_builder`, the
necessary and sufficient witness criterion for statement membership.

```sh
lake build --wfail +Silmaril.Semantics.PwT.Examples.Thms \
  +Silmaril.Proofs.Semantics.PwT.SubstitutionExamples \
  +Silmaril.Proofs.Semantics.PwT.Regression +Silmaril.Proofs.Semantics.PwT.DenotationExamples \
  +Silmaril.Proofs.Semantics.PwT.SequenceExamples +Silmaril.Proofs.Semantics.PwT.BuilderExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.BuilderExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.SubstitutionExamples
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

Coq determines the statement rules here. The separate
[draft READ calculation](#draft-read-and-the-disjunction-law) compares
formula and transformer laws. The [named READ judgment](#named-draft-read-results)
compares result models. [Literal initialization](#literal-initialization-of-a-draft-read)
characterizes completeness after a store. The [draft sequence judgment](#sequential-composition-on-a-finite-value-domain)
checks composition of named results. [Rebracketing](#exact-rebracketing-for-fixed-draft-operands)
gives the exact precondition test. The [relaxed statement fragment](#statement-sets-for-two-relaxed-reads-and-a-literal-store)
checks alternative leaf witnesses. [Observations and completeness](#observations-and-completeness-of-the-two-reads)
compares the same fragment before and after initialization, including
[equality of complete initialized results](#equality-of-complete-initialized-result-sets). The draft's Fig. 1 and its later refinements
describe multiple semantics. In particular, the literal-location READ/WRITE
records cite Def. 9.4. Def. 9.6 adds computed addresses. The README's
reference to 9.6 does not establish that those addresses were mechanized.

## Coverage by source file

“Port” counts a corresponding Lean declaration, allowing representation
changes. Pomset arguments range over structurally valid named models.
“Via” counts an identified specialization, projection or library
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
| Language | 20 | 12 | 0 | 7 | All of `Stmt`, and `Prog.t` as `Program`. `Expr.t`, `eval`, `used_regs`, `used_eregs`, `subst_reg`, `subst_ereg`, `eval_subst_reg`. Zero event valuation, empty event-register list and `expr_eval_substEReg` at a literal give `eval_ereg0`, `no_eregs`, `eval_subst_ereg_val`. Binding and support laws below. |
| Formula | 42 | 20 | 0 | 153 | All definitions through `used_q`, the four `eval_subst_*` laws (reg, loc, ereg_val, q), and `sat_iff`. Support, binding and specializations below. |
| PredTransformer | 14 | 3 | 0 | 0 | All 17 declarations, detailed below. |
| Pomset | 25 | 6 | 1 | 4 | Named models, equivalence, label consistency, well-formedness and completeness. Detailed below. |
| Semantics | 33 | 0 | 0 | 4 | All definitions and statements through `seq_extend`, plus `semantics_more`, `pomset_union_more`, `label_union_more`, `seq_κ_def_more`, `seq_more`, `read_τ_def_more`, `read_more`, `if_κ_def_more`, `if_more`, `skip_more`, `write_κ_def_more` and `write_more`. Open congruences are `zero_or_one_event_more`, `lett_more`, `fence_more` and `par_more`. |
| SeqBuilder | 4 | 0 | 0 | 0 | `tlambda` → `seqLabel`. `SeqBuilder.t`, `props` and `partial_wf` for arbitrary proposed relations. |
| SeqAssoc | 3 | 0 | 0 | 0 | `seq_assoc1`, `seq_assoc2`, `seq_assoc` under their original names. |
| SeqSkipId | 4 | 0 | 0 | 0 | `seq_init_pomset_{r,l}` → `seq_init_{right,left}`. Both `skip_seq_id_*` under their original names. |
| IfClosure | 1 | 0 | 0 | 0 | `if_closure` under its original name. |
| AuxDef | 2 | 1 | 0 | 25 | `func_list`, `func_list_cons`. `lset` via list membership. |
| AuxRel | 0 | 0 | 1 | 244 | `prefix` on a singleton is inlined in `seqPre`. |
| **Total** | **170** | **47** | **2** | **437** | **656 named declarations** |

### Data and logic

[Expressions and formulas](../../../Silmaril/Semantics/PwT/Formula/Defs.lean)
use natural event IDs and values, positive register, location and thread IDs,
and four independent total valuation functions. `eqEE`, `eqLE`, `q`, `neg`,
`disj`, `ff` are primitive. Equivalence is pointwise iff, satisfiability
has a witness, and entailment ranges over **all** worlds.
[Evaluation theorems](../../../Silmaril/Semantics/PwT/Formula/Thms.lean)
identify substitution with evaluating in an updated world. Replacements are
evaluated in the original world. Event/value lists fold from the right.

The nine evaluation and single-substitution specializations are `eval_conj_list` via `holds_conjList`,
`entails_resp_subst_{loc,reg,ereg_val}` and `subst_{reg,ereg_val}_mori`
via `IsPT.mono`, and `subst_{loc,reg,ereg_val}_more` via `pt_respects`.
Dependency-set definitions and the support, congruence and substitution
laws outside the mappings below are open.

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

### Binding read alternatives

[`Substitution.Thms`](../../../Silmaril/Semantics/PwT/Substitution/Thms.lean)
needs no pomset import. Coq `func_list` becomes `Functional` (same key
implies same value), with `func_list_cons` for the tail.
`Expr.subst_ereg_val_list` becomes `Expr.substERegValList`.
Both expression and formula substitution fold from the right. Without
functionality, conflicting values can make reordering observable.

The following ports keep their Coq names. `Formula.Properties` becomes
`Formula`. Support equations are membership equivalences. Substitution
equations are syntactic unless stated otherwise.

| Scope and names | Premises and conclusions |
|---|---|
| Both, `used_regs_subst_reg`, `used_eregs_subst_reg` | Replacing r removes r from ordinary support and preserves event support. Both acquire the corresponding support of the replacement exactly when r occurs. |
| Both, `nin_subst_reg`, `subst_reg_same_reg` | Replacing an absent register or replacing r by itself changes nothing. |
| Expr, `nin_subst_ereg`, `subst_ereg_val_list_ereg` | An absent name is unaffected. Binding an event register yields itself or a literal from a listed pair for that name. |
| Both, `compose_subst_ereg_val_list_subst_reg` | For functional L containing (e, v), first replacing r by event register e then applying L equals applying L then replacing r by v. |
| Formula, `subst_ereg_val_list_alt`, `subst_ereg_val_list_app`, `subst_ereg_val_list_{conj,impl,conj_list}` | Structural action on expressions, right list first on append, distribution through the indicated connectives. |
| Formula, `nin_subst_ereg_val_list`, `subst_ereg_val_list_subst_reg_commute` | Disjointness of listed names from the formula gives identity. Disjointness from the replacement gives commutation with register substitution. |
| Formula, `subst_ereg_val_list_eqv_func_lists`, `subst_ereg_val_list_extract` | For functional L, the same set of pairs suffices for identical syntax. A member binding may be applied before L. |
| Formula, `entails_resp_subst_ereg_val_list`, `subst_ereg_val_list_more` | Any fixed list preserves entailment and logical equivalence. |

Additional Lean laws `Expr.mem_bound` and `Formula.mem_bound` identify
the remaining event support exactly as the original support minus the
listed keys. Both `bind_substReg` laws transform the replacement too,
without a freshness premise. `Expr.nin_bind`, `Expr.bind_hit` and
`pt_substERegValList` supply the identity, lookup and transformer laws.

The new “Via” rows use these projections or specializations.

* Expr (9) — `subst_ereg_val_list_val`, `no_ereg_subst_ereg`,
  `subst_ereg_no_ereg`, `subst_ereg_val_list_no_eregs`,
  `nin_subst_ereg_val_list`, `compose_subst_ereg_subst_reg`,
  `subst_ereg_val_noereg`, `subst_ereg_val_subst_reg_commute`,
  `subst_ereg_val_idemp`.
* Formula (11) — `nin_subst_ereg_val`, `compose_subst_ereg_val_subst_reg`,
  `compose_subst_ereg_val_subst_reg_noereg`, `subst_ereg_val_conj_list`,
  `subst_ereg_val_subst_reg_commute`, `subst_ereg_val_no_ereg`,
  `subst_ereg_val_noereg`, `subst_ereg_val_list_noereg`,
  `subst_ereg_val_list_nin`, `subst_ereg_val_idemp`,
  `subst_ereg_val_list_mori`.

The last entry registers the entailment law with an equal list parameter.
The three other Coq morphisms here, `subst_ereg_val_list_more`,
`read_τ_def_more` and `read_more`, have named Lean congruence theorems.
The latter two use equal event membership for R4 and model equivalence
for READ, respectively, keeping values and guards fixed. Lean supplies
their mathematical content without replicating Coq setoid registration.

#### Dependencies and limits

[Coq's proof of `semantics_wf` for READ][read-proof] distributes binding
over conjunctions and implications, composes the selected replacement
and extracts a label binding. The [order-independent consistency proof
in `SeqBuilder.partial_wf`][seq-proof] uses extensional equality of
functional lists. The new syntactic API also supports these Lean additions
in [`Denotation.Thms`](../../../Silmaril/Semantics/PwT/Denotation/Thms.lean).

1. `Formula.nin_subst_reg` and `lt_fresh` give `readPT_cover`.
   At one index, agreement with R4 for **every** fallback and postcondition
   forces the guard disjunction to be tautological. Otherwise a fresh
   register could change the fallback result while all guards remain false.
   R1 then gives `read_unique`, one active name per world.
2. `nin_subst_ereg_val_list`, `compose_subst_ereg_val_list_subst_reg`
   and fallback commutation give `holds_bound_readPT` for functional
   bindings covering the labels and disjoint from the guards' event
   support. It retains the fallback for arbitrary guard lists.
3. R2, `theta_functional`, guard freshness, substitution congruence
   and `read_unique` give `read_bound`. After applying θ, the READ
   transformer holds exactly when the active alternative's postcondition
   holds, with θ applied first and r replaced by the label value.

For multiple alternatives, `read_unique` is per world. It does not say
that every listed label can be selected. `read_bound` eliminates the
index **under θ**. An S3 dependency or a completeness proof over all
worlds still needs the unbound `holds_readPT` and `holds_readCase`.
For a conditional guard, `Formula.used_eregs_subst_reg` detects names
introduced by register replacement before using the commutation law.
The coverage argument relies on the outer quantification of Coq R4.
It does not transfer to the draft's quantified fallback inside the formula.

[Client checks](../../../Silmaril/Proofs/Semantics/PwT/SubstitutionExamples.lean)
include conflicting bindings, capture, inactive guards and repeated
list entries for two different read alternatives.

[read-proof]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L632-L751
[seq-proof]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/SeqBuilder.v#L115-L165

### Copies with several read names

Import [`SelectedCopy.Thms`](../../../Silmaril/Semantics/PwT/SelectedCopy/Thms.lean)
for the following Lean additions. They extend the [§4.5 copy][selected-paper]
to several alternatives using [Coq R1–R6 and W1–W6][selected-rules].
They add no Coq declaration to the counts above.

Consider the relaxed statement `x := i ; (r := x ; y := r)` with x ≠ y.
By `copy_witness_iff`, membership at P is equivalent to existence of a
[`CopyWitness`](../../../Silmaril/Semantics/PwT/SelectedCopy/Defs.lean).
The witness exposes the operands and the read guards of that particular
derivation. Write wᵢ for w with Qx set to true and x set to i.
A listed read d is `Selectable` if its guard holds in **some** wᵢ.

**For a complete P, every selectable d must match the destination value u.
If i ≠ u, P must order d before the destination write.** The result names
alone do not reveal which guards are selectable.

| Theorem | Scope |
|---|---|
| `CopyWitness.complete_iff` | Exact criterion for a fixed derivation. The initializer is complete, the store list is nonempty, and every read precondition holds in every wᵢ. For every active d in wᵢ and every store e, the store precondition holds with r set to the loaded value, and also with r set to i if d does not precede e. |
| `CopyWitness.selected_necessary`, `unique_store` | Completeness implies the value and dependency constraint and exactly one distinct store name. Repeated entries are allowed. |
| `CopyWitness.complete_iff_values` | The value and dependency constraint suffices for a complete initializer, nonempty store, read preconditions equivalent to Qx and store preconditions equivalent to r = u. Arbitrary stronger preconditions need the full criterion. |
| `copy_observed` | For any complete denotation and any observed destination write, there exists a matching read in P, ordered before the write if i ≠ u. No guard witness is needed by the caller. |

The [client checks](../../../Silmaril/Proofs/Semantics/PwT/SelectedCopyExamples.lean)
recover `Copy.initialized_necessary` from `copy_observed` using the
single-read observation. They also use guards Q and ¬Q, a repeated read
name and initializer 0. With Qx
the second alternative becomes unreachable and can carry label 9 with
no edge to a store of 1 in a complete result. With Qy both are selectable
in different worlds. Both must carry 1 and precede the store.

**Proof dependencies.** `readAlternatives_iff` characterizes the canonical
read by exclusivity, coverage and absence of event registers in its guards.
`read_selected` keeps the actual index D. Using `read_unique`, R6 and
invariance of the postcondition under updates of listed event registers,
`read_afterInit_iff` quantifies over the possible register values in
each wᵢ. W3 gives that invariance for `CopyWitness.store_taut_iff`.
S3 picks the predecessors of a store. S5 uses full read support and
forces the destination list to be nonempty.

For a conditional, `read_afterInit_nonzero` computes when the transformed
register test holds in all wᵢ. Each selectable label must be nonzero, and
its name must belong to D unless i is nonzero. This is a guard theorem.
A branch judgment also constrains both operands, the order and the logical
fields. The next section treats two write arms. Coq permits different read guards and
preconditions and quantifies over fallback registers outside the formula.
The exclusions above use those rules and do not assert the same results
for draft Fig. 1 or Def. 9.4. No fulfillment or reads-from claim follows.

```sh
lake build --wfail +Silmaril.Semantics.PwT.SelectedCopy.Thms +Silmaril.Proofs.Semantics.PwT.SelectedCopyExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.SelectedCopyExamples
```

[selected-paper]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=12
[selected-rules]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L220-L318

### Conditional copies and control dependencies

[Draft §4.6][control-paper] asks when a shared write can lose a control
dependency. Import [`ConditionalCopy.Thms`](../../../Silmaril/Semantics/PwT/ConditionalCopy/Thms.lean)
for the following relaxed program at distinct locations x and y.

```text
x := i ; (r := x ; if (r ≠ 0) { y := r } else { y := k })
```

Write F(z) for k if z = 0 and z otherwise. **A complete Coq result
with a single observed read name d of value u, destination write e of
value v and prescribed edge flag b exists exactly when
F(u) = v and (b or F(i) = v).** `Copy.conditional_possible_iff`
quantifies over full `Denotes` and `Copy.Observes`. Necessity uses
`conditionalCopy_observed`, which finds *some* matching read in the
result, and uniqueness of the observed read name. Sufficiency uses names
0, 1 and 2. The literal arm shares 2 when k = v. Otherwise it is an empty
WRITE with false termination and the W4 update with Qy set to false.

For multiple read names, [`ConditionalCopy`](../../../Silmaril/Semantics/PwT/ConditionalCopy/Defs.lean)
records all the operands. `conditionalCopy_iff` unpacks exactly Coq's
[nonzero statement test][control-stmt]. The general witness also accepts
formula guards. For the results below the guard has no event registers.

| Lean result | Scope |
|---|---|
| `buildBranch_iff`, `Branch.pre_on` | With well-formed arms, a carrier works iff it has their union of names, both induced orders and both label projections. On this union, I3 requires the taken arm to contain the name and its precondition to hold. Outside both arms Coq uses tt. |
| `ConditionalCopy.termination`, `complete_iff` | For two WRITE arms, I5 and W5 reduce to the existence of an enabled write. S5 uses the whole read support. Completeness requires a complete initializer, nonempty write union, all read preconditions after initialization, and the entire I3 formula for each store at every active read value and also at i if the edge is absent. This iff allows stronger preconditions. |
| `unique_store`, `selected_necessary`, `complete_iff_values` | W1 forces one destination name. For a test determined by r, every selectable d must match the taken arm's **name and value** at its loaded value. Without an edge the same name must also match at i. With weakest R3/W3, complete initialization and nonempty union, these tests suffice. No list needs to be duplicate-free. |

The proof applies `read_afterInit_iff` to I3 at the strict predecessors
of e. W3 in both arms and guard freshness give the required invariance.
A guard-only edge condition can fail for a shared write. The
[regressions](../../../Silmaril/Proofs/Semantics/PwT/ConditionalCopyExamples.lean)
realize selectable names 1 and 3 with values 1 and 0, list [1, 3, 1],
i = 0 and k = 1. Opposite arms share write 2 of value 1 with no edges.

**Which guard?** In the §4.6 example the test is r = 1.
`Copy.eq_one_branch` checks the complete literal-write model against
[Coq I1–I5][control-rule], including the transformer at every index.
`Copy.eq_one_coalesces` realizes that formula-level branch without an
edge after any initializer and read. With i = u = 2 and k = v = 1 the
same complete result cannot denote the nonzero statement, even with
different operands. This is a checked counterexample to changing the
guard. It compares two guards within Coq's rules.

Fig. 1 agrees on guarded selection and disjunction for shared names but
limits primitive reads and writes to at most one name. Def. 9.4 ties
read preconditions to guards, quantifies inside the fallback formula
and changes acquiring termination. Coq R4 forces coverage and Coq R5
then gives true termination. No equality of those denotations or general
code-lifting converse follows. Replacing the literal arm with skip would
also change I5 for an empty arm.

[`if_κ_def_more` and `if_more`][control-more] are Coq ports. The first transports I3, the second the whole IFF judgment.
Lean proves their congruence statements without Coq's setoid
registrations. The conditional-copy header theorems are additional
consequences or constructions.

```sh
lake build --wfail +Silmaril.Semantics.PwT.ConditionalCopy.Thms +Silmaril.Proofs.Semantics.PwT.ConditionalCopyExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.ConditionalCopyExamples
```

[control-paper]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=13
[control-rule]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L145-L174
[control-stmt]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L354-L359
[control-more]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L1070-L1109

### A store or skip

Import [`StoreSkip.Thms`](../../../Silmaril/Semantics/PwT/StoreSkip/Thms.lean)
for the second [§4.6 example][control-paper] after initialization.
The Coq statement uses relaxed operations at distinct x and y.

```text
x := i ; (r := x ; if (r ≠ 0) { y := k } else { skip })
```

For a single observed read name d with label value u,
`Copy.storeSkip_possible_iff` gives **necessary and sufficient** conditions
for a model in `Denotes` that is complete and has the specified outcome.
[`Copy.StoreOutcome`](../../../Silmaril/Semantics/PwT/StoreSkip/Defs.lean)
uses the following three cases. The last column specializes
`Copy.storeSkip_guard_iff` to the draft example's test under Coq rules
(`Copy.storeSkip_eq_one_iff`).

| Outcome | Coq statement, r ≠ 0 | Formula branch, r = 1 |
|---|---|---|
| `none`, no destination write of any value | u = 0 | u ≠ 1 |
| `some true`, write of k at e with d < e | u ≠ 0 | u = 1 |
| `some false`, write of k at e without d < e | u ≠ 0 and i ≠ 0 | u = 1 and i = 1 |

[Coq `write_sat`][control-write] forces the literal value k on support.
`StoreSkip.destination` identifies all destination writes in the result.
`atMostOne` counts names, allowing repetitions. `storeSkip_iff` unpacks
the entire statement into the initialized read, both arms, IF and SEQ.
`Branch.skip_right` reduces I3 to the guard conjoined with the write
precondition and I5 to the guard implying write termination.
`Branch.transform_skip` keeps the full W4 transformer on the taken path.
`optionalLiteral_write` realizes both write supports. With no events its
termination is false and its transformer clears Qy. Skip terminates
and preserves the postcondition.

Both conditional examples use `Branch.pre_invariant` and
`initialized_stores_complete_iff`. S3 tests each present store at its
predecessors. S5 tests termination at full read support. For an absent
store this forces the guard false at the loaded value regardless of i.
The proof varies the event register while preserving the active read
guard and the branch test. It never assumes label agreement in every world.

For many reads, `StoreSkip.complete_iff` retains arbitrary preconditions
and a guard without event registers. For a test of r, `selected` forces
every selectable read to agree on presence, and tests i for each missing
edge to the write. `complete_iff_test` makes this an iff with a complete
initializer, read preconditions equivalent to Qx and tautological write
preconditions. The [tests](../../../Silmaril/Proofs/Semantics/PwT/StoreSkipExamples.lean)
exclude a complete result with selectable values 0 and 1 for the nonzero
test, regardless of order. At u = 2 and i = 1 the two guards give
opposite presence outcomes. No draft fallback or termination equivalence
is established.

Three Coq morphism statements are now named congruences.
[`skip_more`][skip-more] and [`write_more`][write-more] expose both directions of
existing transport proofs. `write_κ_def_more` transports the W3 bound
and is used in the WRITE proof. Setoid registrations are omitted.
The new semantic criteria, branch lemmas and witnesses are Lean additions.

```sh
lake build --wfail +Silmaril.Semantics.PwT.StoreSkip.Thms +Silmaril.Proofs.Semantics.PwT.StoreSkipExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.StoreSkipExamples
```

[control-write]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L278-L317
[skip-more]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L775-L783
[write-more]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L859-L904
[merged-paper]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=22

### Two reads sharing an event name

[§9.1][merged-paper] uses event registers to explain the local part of
JMM tc2. Import [`MergedReads.Thms`](../../../Silmaril/Semantics/PwT/MergedReads/Thms.lean)
for the Coq calculation after a relaxed initializer.

```text
x := i ; (r := x ; s := x) ; if (r = s) { y := k } else { skip }
```

**With one name per read, distinct registers and distinct locations,
a present write needs equal read labels.** If the names differ and
the common label differs from i, **both** reads must strictly precede
the write. A shared name needs neither edge. With the canonical empty
WRITE, completeness instead requires unequal label values.

[`TwoReads`](../../../Silmaril/Semantics/PwT/MergedReads/Defs.lean)
records two relaxed READ operands of the same thread at x and their
SEQ result L. Each operand has exactly one name, d or f, with value
u or v. Lists may repeat names. The guards and read preconditions
can vary. S2 forces u = v if d = f. When d ≠ f the order between
them is unrestricted subject to the strict order and SEQ projections.

| Lean result | Hypotheses and conclusion |
|---|---|
| `read_single`, `TwoReads.transform` | Coq coverage selects the only name. S4 uses the same index D twice. Each implication tests Qx, the recorded value and, outside D, the current location value. Both updates leave the event registers unchanged. |
| `consistent_iff`, `eq_afterInit_iff` in `TwoReads` | For r ≠ s, consistency of the transformed equality under θ is exactly u = v, for every D. Truth in **all** worlds after Qx is set and x initialized to i is equivalent to u = v and (d = f or i = u or both names belong to D). |
| `TwoReads.initialized` | A complete literal initializer and weakest R3 on both reads give membership and completeness of the prefix in Coq's statement semantics. |
| `store_required`, `store_iff` | For a complete initializer, r ≠ s, x ≠ y and a skip else arm, completeness forces the present-write test above for any then arm with a relaxed store at y. With a complete prefix and the optional literal WRITE, the presence and absence criteria are exact. S3 takes predecessors in the final order. S5 uses full prefix support. |
| `TwoReads.shared_then` | With d = f and a complete initializer, the very same result satisfies SEQ with the then arm directly, including the transformer at every index and termination. The else arm must denote skip. |

**Guard and valuation boundaries.** Coq [expressions](../../../Silmaril/Semantics/PwT/Formula/Defs.lean)
have no comparison constructor, so the equality uses `Branch`. Both
arms and the prefix have statement denotations. The [tests](../../../Silmaril/Proofs/Semantics/PwT/MergedReadsExamples.lean)
construct a complete result with list [0, 1, 1, 2], no edges, i = 0
and u = v = k = 1. It also denotes the unguarded store after the
prefix. For names 1 and 3 the edge-free guard is label-consistent,
but event-register values 0 and 1 falsify it after initialization.
The tests cover both edges separately, conflicting labels, the empty
WRITE and the special case r = s.

**Redundant read elimination.** `TwoReads.shared_transform` identifies
S4 with the transformer of a read followed by a register copy.
`redundant_read_single` proves the draft's inclusion direction for
the same Coq result of a singleton relaxed read with weakest R3 and
the assignment. `redundant_read_obstruction` refutes the unrestricted
Coq inclusion. Give the read of 1 precondition Qx ∧ r = 0. It is
label-consistent and survives the assignment. In any two-read
derivation of this one-name result the reads must share that name.
When Qx holds, r = 1 and the event register is 0, the first read's
full-support implication is vacuously true. S3 then makes the shared
precondition true, a contradiction. This bare counterexample is
incomplete. Draft Def. 9.1 uses Fig. 1's weakest R3 and a quantified
empty-read fallback. The obstruction does not refute the draft claim.

These semantic results are Lean additions. Four [label consistency
laws][consistency-laws] in [`Model.Thms`](../../../Silmaril/Semantics/PwT/Model/Thms.lean)
are Coq ports, including [entailment transport][consistency-mori]
without setoid registration. This local tc2 result supplies no second
thread, [fulfillment](pwt-fulfillment.md), machine run or RC11 execution.

```sh
lake build --wfail +Silmaril.Semantics.PwT.MergedReads.Thms +Silmaril.Proofs.Semantics.PwT.MergedReadsExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.MergedReadsExamples
```

[consistency-laws]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Pomset.v#L182-L205
[consistency-mori]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Pomset.v#L375-L381

### Draft READ and the disjunction law

Import [`DraftRead.Thms`](../../../Silmaril/Semantics/PwT/DraftRead/Thms.lean)
for fixed locations in [§9.3 Def. 9.4, p. 24][draft-read] of the
*Draft Revision for Artifact Evaluation* at
`db71212434a3d661a882c150458b4337ed68589e` (PDF hash above).
[READ in Fig. 1, p. 11][draft-fig] uses identity for empty support.
[Def. 9.1, p. 22][merged-paper] replaces that fallback with ∀s. ψ[s/r].
Def. 9.4 uses it whenever no listed guard holds, even on nonempty support.

**Under exclusive guards, R4 preserves binary disjunction at a world
exactly when some listed guard holds there.** With no active guard,
choose p to be r = 0. The universal fallback accepts p ∨ ¬p but accepts
neither p nor ¬p, since the domain contains both 0 and 1. This conflicts
with [Def. 4.2 X2][draft-laws] at that world. Even an alternative
implementation agreeing on every postcondition there would fail X2.

[`DraftRead`](../../../Silmaril/Semantics/PwT/DraftRead/Defs.lean)
uses finite lists of names and values, with 0, 1 and every supported
label value in the domain, and the three [§4.1 read modes][draft-domain].
`InDomain` restricts location, register and event-register valuations
to the list. Use this interpretation and in-domain literals for the
draft fragment. The underlying equality-formula library quantifies
over all natural-valued worlds. `formula` is executable at a decidable
index. `transform` accepts any index. Neither asserts lawfulness.

| Clause | Lean result and scope |
|---|---|
| M3a, R3 | `pre` is false outside support and guard ∧ Qx on support. |
| R4 | `holds_fallback` and `fallback_fresh` justify finite conjunction by valuation and by substitution of a fresh register. `holds_transform` tests the postcondition at every value in `Requires`. The inner premise uses κ(e), equivalent to Qx under the active guard. A failed inner implication contributes no value and does not trigger fallback. |
| R5 | `holds_termination` gives true for relaxed, and an active guard **and** Qx for acquire or SC. |
| X1, X3, Def. 4.3, M5a | `conj`, `mono`, `index_mono` and `transform_true` need no coverage. `requires_inDomain` and `mono_inDomain` justify restricting entailment to finite-domain worlds. |
| X2 | `disj_at_iff` characterizes preservation by at most one required value. `disj_iff_active` specializes it under pointwise R1. `isPT_iff` and `isFamily_iff` require coverage of all worlds under global R1. |
| Finite-domain extension | Under global R1, `finite_extension_iff` gives existence of a lawful family agreeing on finite-domain worlds iff **those** worlds are covered. The witness uses a fixed fallback register elsewhere. No Coq READ judgment follows for that extension. |

[Coq R4][selected-rules] quantifies over fallback registers outside
the equivalence. `agrees_readPT_iff` compares every postcondition at
one world with a fixed fallback. `coq_transform` uses Coq coverage
to prove R4 agreement at every index for matching inputs and support.
`coq_termination_iff` proves R5 agreement over finite-domain worlds
exactly for relaxed reads. Qx false separates acquire and SC.
[Regressions](../../../Silmaril/Proofs/Semantics/PwT/DraftReadExamples.lean)
also separate R3 with complementary guards, and finite-domain coverage
from global coverage.

These 20 theorems and 11 examples add **zero** Coq ports. The module
supplies formula operations and comparisons. R1 is a premise where
needed. It does not construct draft labels (R2), enforce freshness
(R6), define statement membership or transfer the earlier examples.
The named judgment below supplies R2 and R6.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftRead.Thms +Silmaril.Proofs.Semantics.PwT.DraftReadExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftReadExamples
```

[draft-read]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=24
[draft-fig]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=11
[draft-laws]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=8
[draft-domain]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=7

### Named draft READ results

Import [`DraftReadResult.Thms`](../../../Silmaril/Semantics/PwT/DraftReadResult/Thms.lean)
for [Def. 9.4][draft-read] with the laws of [Defs. 4.2–4.4][draft-model].
The [judgments](../../../Silmaril/Semantics/PwT/DraftReadResult/Defs.lean)
take explicit guard and value witnesses. `a.Clauses α P` checks the raw
clauses at fixed location `a.x`. `a.Result α P` additionally checks
disjunction. **Given the clauses, a result exists on that same P exactly
when every in-domain world activates a guard** (`Clauses.result_iff`).

| Draft requirement | Interpretation and checks in `DraftRead` |
|---|---|
| M1, M2, M6, R2 | `Clauses.projection` identifies the existing ordinary pomset with the supported names, plain loads and named dependency order. The thread tag is an encoding parameter. Repetition adds no occurrence. `named_dep` restricts a supplied strict order to support. Def. 9.4 gives no extra empty-order clause. |
| R1, R6 | `clauses_named_iff` requires exclusivity of guards at in-domain worlds and the syntactic absence of **all** event registers in each supported guard, following the prose below R6. |
| M3a, R3–R5 | Outside support κ is literally ff. On support κ agrees with guard ∧ Qx on the domain. `Clauses.holds_transform` and `holds_termination` express R4 and R5 using P's own κ, including the universal fallback and the disjunction κ(E). |
| M4, M5a | `Clauses.conj`, `mono`, `index_mono` and `transform_true` give X1, finite-domain X3, index monotonicity and M5a. `Result.disj` gives X2. Under global R1, `Clauses.extension_iff` reuses the lawful extension exactly for covered results. |

[`Read` in Coq][selected-rules] uses tt outside support.
`withOutside` changes only those preconditions. The carrier, labels,
order, supported preconditions, transformer and termination are preserved.

* `of_coq_iff` starts from any Coq derivation with matching inputs and
  the same set of names. After setting outside κ to ff, the draft result
  holds iff the mode is relaxed and supported κ agrees with guarded R3
  on the finite domain. Coq R3 alone only entails Qx.
* `named_coq_iff` starts from the canonical `named` formulas with
  outside κ set to tt. Coq READ with the specified witnesses holds iff
  the mode is relaxed, the guards are exclusive and cover **all**
  natural-valued worlds, every guard omits event registers (including
  off support), and the supported order is empty.
* `Clauses.nonrelaxed` excludes Coq statement membership even with
  different witnesses. Set Qx false in the all-zero world. Draft R5b
  fails there and Coq termination holds. The
  [examples](../../../Silmaril/Proofs/Semantics/PwT/DraftReadResultExamples.lean)
  check covered acquire, a relaxed edge between alternatives, an
  uncovered candidate, and agreement with reordered and repeated names.

This adds 14 theorems and 5 examples, bringing draft READ to **34
theorems and 16 examples**. Coq coverage is unchanged. Finite-domain
monotonicity permits substitution of equivalent postconditions in a
composite transformer over that domain. The extension theorem supplies
no Coq WF or draft sequence judgment. The literal initializer below
uses finite-domain laws directly.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftReadResult.Thms +Silmaril.Proofs.Semantics.PwT.DraftReadResultExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftReadResultExamples
```

[draft-model]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=9

### Literal initialization of a draft READ

Import [`DraftInit.Thms`](../../../Silmaril/Semantics/PwT/DraftInit/Thms.lean).
**For a complete single literal write followed by a lawful draft read
of the same location, the result is complete exactly when the read
has one distinct name.** This holds for every admitted order and for
relaxed, acquire and SC reads. Duplicate list entries count once.

[`DraftRead.InitSeq`](../../../Silmaril/Semantics/PwT/DraftInit/Defs.lean)
is the judgment for these two operands only. It uses [Fig. 1
S1–S6][draft-fig], the [§4.7 read index and §4.8 local state][draft-index],
[Def. 9.4 WRITE and READ][draft-read] and [Def. 4.4 C3/C5][draft-model].
The store is relaxed, with name h, guard tt and label value equal to
the literal i ∈ V. Q is initially free.

| Clauses | Checks in `DraftRead` |
|---|---|
| W1–W6 | `initWrite_spec` gives the singleton, label, matching precondition, W4 substitution and W5 termination. The constant guard is fresh. κ(E) is true. `initWrite_eval` and `afterInit_inDomain` identify the domain-preserving update to x = i and Qx = true. `initWrite_complete` proves the finite laws and completeness. |
| S1, S2, S6 | `InitSeq.fresh` excludes store/load overlap by label. `Union` preserves and reflects both orders. `buildInit_iff` checks freshness and exact restriction to the read names for any supplied strict order. `initSeq_exists` can leave the store isolated. |
| S3 | `seqCondition` disjoins left κ with transformed right κ. Reads use the full left support, other names their strict predecessors. `buildInit` reuses `buildSeq` with ff outside. Agreement is proved even there because the literal transformer preserves ff. `InitSeq.holds_pre` reduces read κ to its guard after initialization. |
| S4, S5 | `InitSeq.holds_transform` evaluates the right transformer at the same index in the updated world. `InitSeq.terminates` uses coverage and Qx there to discharge even R5b. |
| M1–M6, C3, C5 | `Result.lawsOn` and `InitSeq.lawsOn` use finite-domain entailment. Disjunction comes from the covered right operand. `InitSeq.complete_iff` uses R1 to exclude simultaneous truth of two distinct guards and coverage to prove sufficiency for one name. |

The [comparison](../../../Silmaril/Proofs/Semantics/PwT/DraftInitExamples.lean)
uses x := 1 followed by one relaxed read with names 5 and 6, both
labelled 1, guarded by r = 0 and its negation. Coq's `readAlternatives`
uses Qx at **both** names. The Coq pair has statement membership and
is complete. The draft pair has the **same ordinary core**. No draft
result with that read operand is complete, regardless of order.
This concerns alternatives of one read. It does not address coalescing
across two read statements. Another example uses an acquire guard
covered over {0,1} whose transformer fails global `IsFamily`.

This adds 13 draft theorems and 4 examples, for **47 theorems and 20
examples** across the three draft modules. Coq counts are unchanged.
Completeness imposes no reads-from or value match between the store
and load here. No general WRITE, sequence, associativity or machine
correspondence follows from this specialization. The general judgment
below checks what happens at names absent on the right.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftInit.Thms +Silmaril.Proofs.Semantics.PwT.DraftInitExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftInitExamples
```

[draft-index]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=14

### Sequential composition on a finite value domain

Import [`DraftSequence.Thms`](../../../Silmaril/Semantics/PwT/DraftSequence/Thms.lean)
for [`DraftRead.SeqOn`](../../../Silmaril/Semantics/PwT/DraftSequence/Defs.lean).
In `a.SeqOn P A B`, a supplies only the finite value domain. A and B
are arbitrary named models satisfying `a.LawsOn`. This is a relation
on proposed results for fixed operands. It uses [Fig. 1 S1–S6][draft-fig]
with [§4.7][draft-index]. It checks S3 on the result carrier, where
the label in §4.7 is defined. Outside that carrier [M3a][draft-model]
requires literal ff. The stronger interpretation of S3 at every name
has a separate, exact test.

| Requirement | Theorems in `DraftRead` |
|---|---|
| S1, S2, S6 | `shape_iff` needs no logical assumptions. Shared names must have identical labels, including thread, and the supplied strict order must restrict exactly to both operand orders. `buildOn_iff` uses the same `SeqBuilder.Compatible` criterion for lawful operands. `projects_left`, `projects_right` and `projects_induced` recover the induced ordinary pomsets. |
| Index transport | `LawsOn.transport` compares indices agreeing on the operand and postconditions agreeing on the domain. `project_index` transports the full support for reads and strict predecessors for other retained names. Names and event registers stay fixed. |
| S3 and M3a | `buildOn` keeps κ₁ ∨ τ₁(κ₂) even at a left-only name, where κ₂ is ff. `SeqOn.all_names_iff` extends S3 to every name iff τ₁ at the empty index preserves ff on the domain. Absent names have no predecessors and the library default label is a non-read. |
| S4, S5, M4, M5a | `SeqOn.lawsOn` derives all result laws from finite operand laws. S5 is ✓₁ ∧ τ₁ at the full left support applied to ✓₂. Given both bracketings, `SeqOn.rebracket_effects` proves agreement of termination and of the composite transformer at every index, including on Q formulas. It asserts neither existence nor agreement of event preconditions. |
| Literal specialization | [`initSeq_iff`](../../../Silmaril/Semantics/PwT/DraftInit/Thms.lean) identifies the previous all-name judgment with `SeqOn` for an in-domain literal and a lawful READ. `SeqOn.after_literal` sets x to i and Qx to true before evaluating any right transformer or termination. `SeqOn.init_complete_iff` recovers the one-name criterion. |

**Coverage alone does not justify dropping τ₁(ff).** The
[regression](../../../Silmaril/Proofs/Semantics/PwT/DraftSequenceExamples.lean)
uses complementary guards at names 5 and 6, both labelled 0.
Take Qx true, r = x = 0 and event registers equal to 1. The active
name's R4 implication is vacuous at every index. S3 at an absent
name would contradict M3a. On the carrier, sequencing with skip
has a result, but S3 makes the inactive name's precondition true
at this world. The fixed left model cannot itself be the result.

The world is in-domain and disagrees with the load labels.
[Appendix A.3][draft-strict] discusses failure of preservation of
ff and proposes label consistency. This test uses Defs. 4.2–4.4.
It does not decide equality of sets of statement results in Lemma 4.5.
The next section checks S3 at names missing from intermediate carriers.
No global `IsFamily`, Coq WF, general draft associativity or
equivalence of the profiles is inferred.

This adds **10 theorems and 4 examples**. The four draft modules
now contain **57 theorems and 24 examples**. `LawsOn`, `CompleteOn`
and `seqCondition` moved to the reusable header with unchanged names
and signatures. The existing initializer header re-exports them.
No Coq coverage changes.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftSequence.Thms +Silmaril.Semantics.PwT.DraftInit.Thms \
  +Silmaril.Proofs.Semantics.PwT.DraftSequenceExamples +Silmaril.Proofs.Semantics.PwT.DraftInitExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftSequenceExamples
```

[draft-strict]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=34

### Exact rebracketing for fixed draft operands

Import [`DraftAssoc.Thms`](../../../Silmaril/Semantics/PwT/DraftAssoc/Thms.lean).
Given one bracketing with leaves A, B, C and final model P, **the other
bracketing exists at that same P exactly under `Absorbs`**. No disjointness
premise is needed. This is a theorem about the `SeqOn` judgment above.

**Source scope.** [Fig. 1 S3][draft-fig] leaves the quantifier on e
implicit. [M2][draft-model] defines labels only on the carrier, and
[§4.7][draft-index] tests the result label. `SeqOn` is the carrier
interpretation, including left-only names. M3 also defines κ everywhere.
[`SeqTotal`](../../../Silmaril/Semantics/PwT/DraftAssoc/Defs.lean)
separately imposes the raw equation at all names using the library's
default label. [§4.1][draft-laws] defines ≡ by mutual entailment.
[Appendix A.3][draft-strict] adds preservation of λ-inconsistency
(X4), without redefining ≡ in S3. Neither judgment restricts the
finite-domain worlds to valuations agreeing with load labels.
[Coq `seq_κ_def`][coq-s3] explicitly omits the transformed term
when the right operand lacks e. That is a third convention.

For each name e in A but in neither B nor C, take D = `eventIndex P e`.
This is the full ambient support for a read, otherwise its strict
predecessors. Write T and U for the transformers of A and B at D.
`Absorbs` requires the following implication throughout the domain.

```text
T(U(ff))  ⊨  κA(e) ∨ T(ff)
```

* `SeqOn.pre_assoc_iff` proves this exact test for S3. Both intermediate
  orders and labels must project from P, whose support is the union
  of the three leaves. On the left the three contributions are κA,
  T(κB) and T(U(κC)). On the right, X2 expands T over the disjunction
  at names in B or C. Elsewhere M3a sets the intermediate κ to ff.
* `buildOn_projects` constructs the missing intermediate by restricting
  P's order. `SeqOn.assoc_right_iff` and `assoc_left_iff` use the criterion
  above and S4/S5 agreement. They preserve the **exact final model**,
  its names and its order. The projections guarantee matching labels
  on overlaps and preserve and reflect the orders.
* `assoc_strict_middle` proves the two-way existential law if B preserves
  ff at full support. Index monotonicity then suffices at every D.
  Absorption is also automatic if every name of A belongs to B or C.
* `assoc_total` proves the separate all-name law under absorption
  and preservation of ff at the **empty** index by A and B.

**Disjointness alone fails.** The
[examples](../../../Silmaril/Proofs/Semantics/PwT/DraftAssocExamples.lean)
use two covered singleton reads at different locations followed by a
literal store. The names are disjoint and the order empty. Both load
labels are 0. Take Qx false, Qy true, and the second event register
equal to 1. At this in-domain world the first precondition is true on
the left and false on the right. Transformers and termination agree.
No replacement intermediate gives the same P in either direction
with these fixed leaves. The world disagrees with the second label.
This singleton example cannot satisfy `SeqTotal` for the middle read
followed by the store.

**All four steps can satisfy total S3 and still fail absorption.**
A [second witness](../../../Silmaril/Proofs/Semantics/PwT/DraftAssocExamples.lean)
uses V = {0,1}, empty order and three disjoint operands. Each read
has two alternatives and selects the label opposite to the local
value. The last operand is a relaxed literal store.

* At the empty index, the active label and local value together
  admit either event-register value under R4. Each read thus
  preserves ff there. Both bracketings satisfy `SeqTotal` at
  both steps, for every name and in-domain valuation.
* Take x = y = 0, Qx false and Qy true. The active names 1 and
  4 both have label 1. Event register 1 is 1 and register 4 is 0.
  Only the latter disagrees with its label. At name 1, §4.7 uses
  the full left support. Including 4 in the index removes the
  local-value option from R4 for the second read. It can now
  transform ff to true.
* The first read's precondition holds on the left and fails on
  the right. S4 and S5 agree. No other intermediate preserves
  either exact result for the same leaves, even under `SeqOn`.

The six rebracketing theorems and eight examples bring the draft
totals to **63 theorems and 32 examples**. Coq counts are unchanged. The next section allows
different leaf witnesses in a small statement fragment.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftAssoc.Thms +Silmaril.Proofs.Semantics.PwT.DraftAssocExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftAssocExamples
```

[coq-s3]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v#L108-L135

### Statement sets for two relaxed reads and a literal store

**Changing the leaf witnesses cannot recover the left-associated
result in this fragment.** Use the [finite leaf sets and existential
composition](../../../Silmaril/Semantics/PwT/DraftFragment/Defs.lean)
and [observational test](../../../Silmaril/Semantics/PwT/DraftFragment/Thms.lean).
For fixed α and V, take relaxed reads `r := x` and `s := y`
with x ≠ y, followed by a relaxed literal store `z := i`.
The result sets include incomplete models. There is no restriction
to a particular choice of support, list multiplicity, labels,
guard witnesses, compatible order or intermediate model.

* `Reads` existentially quantifies the [Def. 9.4][draft-read] READ
  inputs with the specified register, location, mode and set of values.
  `Stores` uses W1–W6 for an in-domain literal, including W1 on κ
  and W6 on the supported guards. A store can have zero or several
  names. `initWrite_stores` admits the literal singleton.
* `seqSet` lifts either binary judgment by the two existentials of
  [Fig. 1][draft-fig]. `SeqOn` is the carrier interpretation of
  [§4.7][draft-index]. `SeqTotal` also imposes S3 outside the carrier.
  Both quantify over all in-domain worlds.
* `SeqOn.first_read_names` identifies the entire first support in
  any right-associated derivation. Exactly the result loads at x
  belong to that leaf. None can belong to the suffix, even if z = x.
* `Clauses.no_q` shows that when Qx is false, R3 is false and R4
  cannot transform ff to true at any index. This uses no X2 and
  covers the inactive fallback. `SeqOn.read_only_pre` uses M3a on the
  suffix. Thus `read_read_store_pre` proves **κ(e) entails Qx**
  throughout the domain for every result load at x on the right.
* `read_read_store_separates` turns a violation on the left with total
  S3 into a left-only result of **each** interpretation. The
  [two checked applications](../../../Silmaril/Proofs/Semantics/PwT/DraftAssocExamples.lean)
  use r = s, z = x, i = 0 and V = {0,1}. Register reuse is allowed in
  [§9][draft-domain]. The singleton example separates the carrier
  interpretation. The two-alternative example separates both at the
  same named result. A load precondition holds there with Qx false.

This disproves the left-to-right inclusion for the clause-defined
fragment. The separating world disagrees with a load label.
The result is specific to the chosen precondition equations and
ordinary finite entailment. It does not establish a separation for
complete observations, label-consistent entailment, the Coq
membership-sensitive rule, or unrefined Fig. 1. No general draft
statement interpreter is defined. Six new public theorems and two
examples bring the draft totals to **69 theorems and 34 examples**.
Coq coverage is unchanged.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftFragment.Thms +Silmaril.Proofs.Semantics.PwT.DraftAssocExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftAssocExamples
```

### Observations and completeness of the two reads

[DraftObservation](../../../Silmaril/Semantics/PwT/DraftObservation/Defs.lean)
keeps the same leaves. `Bracketed` admits either binary tree on
fixed operands A, B, C. `Prefix` composes two matching singleton
literal stores as `x := i ; (y := j ; P)`, where P is the entire
suffix and i, j are in the value domain. Every step retains the
label and order restrictions. The prefix uses carrier S3.

The [theorems](../../../Silmaril/Semantics/PwT/DraftObservation/Thms.lean)
give three different tests.

1. **At one valuation.** For each read assume its Q is false or
   its event registers agree with its load labels. X2 gives an
   active guard and R1 makes its name unique. R4 tests the
   postcondition at the corresponding register update for every
   index (`Reads.evaluates`). With successive worlds w, u, v,
   either tree gives κA(e)(w) ∨ κB(e)(u) ∨ κC(e)(v), even outside
   the carrier. `Bracketed.pre_agree` compares any two such
   derivations at every name, with the same operands and arbitrary
   compatible orders. `agree_exists` supplies a simultaneous
   agreeing world with both Q symbols true. S4 and S5 already
   agree at **all** in-domain worlds by `SeqOn.rebracket_effects`.
2. **Before initialization.** Set both Q symbols false. A first
   load exists, neither read can enable it and the trailing store
   cannot share its label. C3 fails for every choice of leaves,
   even if x = y (`Bracketed.incomplete`). This covers both S3
   interpretations by `of_total`.
3. **After initialization, x ≠ y.** In a common agreeing world,
   C3 forces every read name to have an active guard at its own
   step. R1 permits only one distinct name per read
   (`unique_reads`). With a complete trailing store this is also
   sufficient (`initialized_iff`). Read substitutions preserve
   both Q symbols. The sufficiency proof checks C3 and C5 even
   at worlds that disagree with the labels. It requires no match
   between the initializer values and the load labels.

For **all-name S3** the same prefix cannot yield a complete
result, even allowing any admissible trailing store. A singleton
read can transform false to true at the empty index. Set Q true
and the location equal to the load label, then choose a different
event-register value. This violates `SeqOn.all_names_iff`
(`Reads.not_total_singleton`, `Bracketed.total_incomplete`).
The obstruction is inside the suffix in either tree.

The [checked examples](../../../Silmaril/Proofs/Semantics/PwT/DraftAssocExamples.lean)
include the four uninitialized results above. With fresh writes
of 0 to x and y, the singleton carrier results are **both complete**
and have the same names, supported labels, empty order, transformer,
and finite-domain preconditions and termination. This compares
specific observations. The result below covers arbitrary store
witnesses for complete initialized models. Agreement is a
hypothesis of the pointwise comparison only. Neither judgment
restricts entailment to label-consistent worlds. No reads-from
or machine execution is inferred.

Nine public theorems and five examples bring the draft totals to
**78 theorems and 39 examples**. Coq coverage is unchanged.

#### Equality of complete initialized result sets

[`complete_read_read_store_assoc`](../../../Silmaril/Semantics/PwT/DraftObservation/Thms.lean)
proves the following for **carrier S3**. Fix the finite domain, thread,
distinct locations x, y, registers r, s, and literals i, j, m. Use
the relaxed leaves A = `r := x`, B = `s := y`, C = `z := m`.
For **each complete T**, membership of T in
`x := i ; (y := j ; ((A ; B) ; C))` is equivalent to membership in
`x := i ; (y := j ; (A ; (B ; C)))`. Both initializers are the
matching singleton writes of `Prefix`. Membership checks the literal
ranges. The registers may coincide and z may be x or y.

The observation is **the identical T**. Its event list (including
multiplicities), ordinary pomset, name bijection, preconditions,
indexed transformer and termination are unchanged. Internal judgments
compare formulas over the finite domain. `complete_prefix_assoc`
keeps the three leaf models fixed. None needs to be complete.
The statement theorem quantifies over all admissible witnesses and
orders. The construction reuses the initializer names and allows
overlap wherever S2 and S6 permit it.

The [proof of rebracketing](../../../Silmaril/Semantics/PwT/DraftAssoc/Thms.lean)
uses `SeqOn.pre_assoc_at_iff` to test absorption at one world.
`assoc_enabled_context` builds the opposite intermediate in the
original suffix order. Only the suffix preconditions may need to
change. After initialization, the sole first-read name is enabled
by Qx and guard coverage, so absorption holds even when the event
register disagrees with its label. Recomputing the inner prefix
preconditions therefore leaves the outer S3 equation true for T.

[Both directions have concrete witnesses](../../../Silmaril/Proofs/Semantics/PwT/DraftAssocExamples.lean).
One uses fresh initializer names. Another shares the x initializer
with the trailing store and orders the y initializer before its load.
These results leave open equality of the **unfiltered** initialized
sets. They do not give an all-name transfer, a general draft
associativity law or a trace correspondence.

Four public theorems and two examples bring the draft totals to
**82 theorems and 41 examples**. No Coq entries changed.

```sh
lake build --wfail +Silmaril.Semantics.PwT.DraftObservation.Thms +Silmaril.Proofs.Semantics.PwT.DraftAssocExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.DraftAssocExamples
```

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
| `θ`, `lconsistent`, `pomset_equiv_lset_θ`, `generalized_lconsistent_more` | `loadValues` (specialized as `Model.theta`), `Model.Consistent`, `equivalent_theta`, `consistent_equiv`. |
| `theta_func_list`, `theta_app`, `theta_list_minus`, `theta_lbl_eqdom`, `theta_map_fst` | Same names. For arbitrary lists and labels, θ is functional, distributes over append and difference, depends only on labels on the list, and projects to exactly the subsequence of reads. Difference removes every copy of each excluded name. |
| `tautology_lconsistent`, `lconsistent_mori`, `lconsistent_disj`, `q_lconsistent` | Same names. Tautologies and Q are consistent. Entailment transports consistency, as does either injection into a disjunction. |
| `wf_pt_se_indep_list` | `external_list` |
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

## Sequential witnesses and laws

[Coq's SeqBuilder.v][builder] takes **any** relation. The Lean
[`SeqBuilder.t A B r`](../../../Silmaril/Semantics/PwT/Builder/Defs.lean)
stores just these inputs. It derives the concatenated list, left-biased
labels, S3 preconditions at r, S4 family and S5 termination. The operands have the structural
constraints of named models. There is no such restriction on r.

| Coq premise or conclusion | Lean |
|---|---|
| `PE1`, `PE2`, `EQLAB`, `EQ` | Apply `denotes_wf` to both same-thread derivations. `Agree` equates labels on shared names. Coq substitutes `P12 = t`. The Lean lemmas take the resulting operand WF and agreement directly and state their conclusions on the proposal. |
| `props` | `SeqBuilder.props` gives both operand WFs, support union, both label projections (also the label union), disjointness of the projected θ of any list difference from the excluded list, and equivalence of each family at the union and its own support. |
| `partial_wf` | `SeqBuilder.partial_wf` gives all seven conclusions. PT and index monotonicity are bundled in `family`. The others are consistency reflection, external substitution, termination entailment, default labels and true preconditions off support. |
| `seq_κ_def_more`, `seq_more` | Equivalence of operands, pointwise identical labels and extensionally equal relations preserve S3 given left WF. Equivalence in all three slots preserves Seq in both directions with no additional premises. |

The following [realization results](../../../Silmaril/Semantics/PwT/Builder/Thms.lean)
are Lean additions.

* `SeqBuilder.realizable_iff` characterizes exact representation of all
  six fields by irreflexivity, transitivity and support of r. No edge
  can disappear. `realize_spec` preserves list multiplicity and formula
  syntax even without operand WF or agreement.
* `realize_seq_iff` characterizes Seq for that realization, assuming both
  operands are well formed. `Compatible` requires agreement and **exact**
  order restrictions to both operands.
* `rebuild` takes any Seq judgment and proposes the result's own order.
  It recovers a compatible witness up to `Model.Equivalent`.
  `denotes_seq_iff_builder` proves membership at the original result iff
  such a witness exists with both operand denotations at the same thread.
  Equivalence allows the given result to list a shared name once.
  This is an existential characterization. It gives no decision procedure.

The [client tests](../../../Silmaril/Proofs/Semantics/PwT/BuilderExamples.lean)
exercise list difference, repeated IDs, invalid edges, conflicting labels
and representative changes. The [strict builder](../../../Silmaril/Semantics/PwT/Sequence/Defs.lean)
restricts a strict ambient relation to the union. This restriction is
useful for rebracketing, where the ambient order can mention other names.

For well-formed operands and label agreement on overlap, `buildSeq_wf`
gives full well-formedness in this representation. In particular
`reflects_in` lifts consistency reflection to a larger support by commuting
the extra read-label substitutions through each transformer.
`buildSeq_iff` characterizes membership in Seq exactly by label agreement
and preservation **and reflection** of each internal order.
`buildSeq_projects` constructs an intermediate witness from two named
projections of the ambient model. `projects_induced` gives a public
`Pomset.Iso` to the induced subpomset. The name-based relation imposes no
down-closure or conditions on the logical fields.

For every α, statements A, B, C, expression e and result P, the
[sequencing theorems](../../../Silmaril/Semantics/PwT/Sequence/Thms.lean)
give the following comparisons of membership at P.

| Source | Statement |
|---|---|
| Lemma 4.5b, `seq_assoc1` | ((A then B) then C) implies (A then (B then C)). |
| `seq_assoc2`, `seq_assoc` | Reverse implication and equivalence. |
| Lemma 4.6e, `if_closure` | (if e then A else B) followed by C implies if e then (A followed by C) else (B followed by C). |
| Lemma 4.6c, `if_same` | A implies if e then A else A. Additional paper result. |

The proofs form the missing intermediate models by restricting P. Family
agreement permits a common ambient index on the relevant supports. For
reads this is the full support, otherwise the strict predecessors of the
event. The eight possible support memberships handle coalescing. Binary
disjunction preservation suffices even when a transformer does not
preserve falsity. No disjointness or new order axiom is needed.

In §4.4, `repeated_store_coalesces` admits one occurrence of a literal
write for two consecutive identical statements. `repeated_store_separates`
admits two ordered occurrences and excludes that result for a single
statement. `literal_complete` covers both witnesses. These examples
generalize over the literal, location and thread. The first witness
alone does not establish inclusion for *every* single-write result.
[Client checks](../../../Silmaril/Proofs/Semantics/PwT/SequenceExamples.lean)
also reject conflicting labels and loss of an internal edge.

## When does a register copy need a dependency?

The [§4.5 example, pp. 12–13][copy-paper] copies a relaxed read from x
through register r into a relaxed write to y. The [Copy
API](../../../Silmaril/Semantics/PwT/Copy/Thms.lean) derives the example
from the fixed-location Coq [READ, WRITE and SEQ rules][copy-rules].
There is no corresponding example lemma in the Coq artifact. The Coq
declaration counts above are unchanged.

For distinct x and y, prefix the copy with a relaxed literal write of i
to x. Observe one read name d labelled with v and a write e to y labelled
with u. [`Copy.Observes`](../../../Silmaril/Semantics/PwT/Copy/Defs.lean)
allows repeated names, other writes and extra order. `Copy.possible_iff`
characterizes **existence** of a complete denotation with that observation.

| Values | With d < e | Without d < e |
|---|---|---|
| v ≠ u | Impossible | Impossible |
| v = u, i ≠ u | Possible | Impossible |
| v = u = i | Possible | Possible |

`initialized_necessary` covers arbitrary derivations, including different
guards. The proof uses R4 at fallback r in worlds where r and the event
register agree. The write precondition then forces the stored value whether
a guard fires or the fallback applies. For sufficiency,
`initialized_denotes` and `initialized_complete_iff` use three names and
either the single edge or empty order. They make no claim that every model
with the listed values and edge is complete. With aliasing, the observed
store could be the initializer. The [tests](../../../Silmaril/Proofs/Semantics/PwT/CopyExamples.lean)
exhibit that counterexample. No reads-from, fulfillment or minimality
constraint is imposed.

The draft assumes Q true and a bound register. The following comparisons
use a single always-enabled read at name 1 and a register write at name 2.

* `store_pre` gives the pointwise S3 formula. With Qx true,
  `bound_store_pre` varies the Coq event register over **all** naturals.
  The condition becomes v = u and either d < e or the local value of x
  equals u. This recovers the draft calculation with an explicit binder.
* With a free event register, `store_satisfiable` holds even for unequal
  values. Label consistency instead fixes that register to v.
  `store_consistent_iff` requires just v = u.
* `bare_incomplete` excludes every complete Coq result of the unprefixed
  program, since the read requires Qx and a world may set it to false.
  The literal prefix sets Qx to true and x to i. S5 uses the full read
  support even when the edge is absent (`pair_term`).

```sh
lake build --wfail +Silmaril.Semantics.PwT.Copy.Thms +Silmaril.Proofs.Semantics.PwT.CopyExamples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.CopyExamples
```

[copy-paper]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=12
[copy-rules]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v

## Remaining development in dependency order

1. Finish the supporting formula, relation and congruence laws identified
   in the inventory. Distinguish auxiliary Coq registrations from reusable
   interface theorems. Keep malformed raw records outside the model type.
2. For the next [§9.1][merged-paper] example put the second read
   inside the then arm of the equality-to-one branch. Reuse
   `read_single` and `Branch.pre_on` to calculate the shared
   read and write preconditions. Check S5 separately for a complete
   initialized result. The two reads no longer form a standalone
   sequential prefix. Def. 9.4 in §9.3 concerns multiple alternatives
   in one statement.
   Keep Fig. 1 and refinements distinct. Lemma 4.6d,f,g, reverse inclusions
   and augmentation (4.7) need separate proofs.
3. RF and fulfillment (5.1–5.3), phantom events and extraction (7.1–7.4),
   RMWs (9.2–9.3), computed addresses (9.5–9.6), downsets and alternative
   Q and termination rules (App. A), Arm lowering, LDRF-SC and further
   examples (Apps. B–D) have no corresponding developments in these Coq
   files. Test selected [PwTer fixtures][fixtures] only against the profile
   they exercise. A bounded litmus outcome alone gives no universal
   exclusion theorem.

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

**Beyond the checked single-cell comparison.** Start with a fixed loop-free program,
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
semantics relating state updates and read choices to indexed τ. The
[observation bridge](pwt-observations.md) gives no general refinement to
SPARC TSO, V2 or RC11.

[pdf]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/paper.pdf
[src]: https://github.com/weakmemory/pwt/tree/db71212434a3d661a882c150458b4337ed68589e/src
[guide]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/ARTIFACT.md
[imm]: https://github.com/weakmemory/imm/blob/b2c6474c96f30808fbf06b65729eabba4db0d9d4/src/basic/Events.v
[tool]: https://github.com/graymalkin/pomsets-with-predicate-transformers/tree/dcbb847df3e6d54363aadd536d3e5a7a534d6c9d
[fixtures]: https://github.com/graymalkin/pomsets-with-predicate-transformers/tree/dcbb847df3e6d54363aadd536d3e5a7a534d6c9d/data/tests
[rc11]: https://github.com/graymalkin/pomsets-with-predicate-transformers/blob/dcbb847df3e6d54363aadd536d3e5a7a534d6c9d/src/rc11.ml#L81-L94
[builder]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/SeqBuilder.v
