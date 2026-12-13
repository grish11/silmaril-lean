# The Leaky Semicolon

Import [`Silmaril.Semantics.PwT.Thms`](../../../Silmaril/Semantics/PwT/Thms.lean)
for the public API, or [`Defs`](../../../Silmaril/Semantics/PwT/Defs.lean) for
computations. The namespace is `Silmaril.Semantics.PwT`. This layer proves
laws of formulas, transformers and individual semantic rules. **Program
membership, well-formedness of a PwT, and the laws of the semicolon as a
program operator are open.**

```sh
lake build --wfail +Silmaril.Semantics.PwT.Thms +Silmaril.Proofs.Semantics.PwT.Regression
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Regression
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
| Language | 7 | 3 | 0 | 29 | `Expr.t`, `eval`, `used_regs`, `used_eregs`, `subst_reg`, `subst_ereg`, `eval_subst_reg`. Zero event valuation, empty event-register list and `expr_eval_substEReg` at a literal give `eval_ereg0`, `no_eregs`, `eval_subst_ereg_val`. |
| Formula | 26 | 9 | 0 | 180 | All definitions through `used_q`, the four `eval_subst_*` laws (reg, loc, ereg_val, q), and `sat_iff`. Specializations below. |
| PredTransformer | 14 | 3 | 0 | 0 | All 17 declarations, detailed below. |
| Pomset | 0 | 0 | 4 | 32 | `wf` fields `wf_pt`, `wf_pt_family` and consequences `wf_pt_family_{subset,equiv,equiv_on_E}` via `IsFamily.mono` and `family_agree`. |
| Semantics | 2 | 0 | 5 | 30 | `seq_κ_def` → `seqPre`, `read_τ_def` → `readPT`. Components of `SEQ`, `IFF`, `READ`, `WRITE`, `semantics_wf` below. |
| SeqBuilder | 0 | 0 | 2 | 2 | Three fields of `t` and the two family facts of `partial_wf`. |
| SeqAssoc | 0 | 0 | 0 | 3 | Both inclusions and `seq_assoc` open. |
| SeqSkipId | 0 | 0 | 0 | 4 | Two constructor lemmas and two denotation equalities open. |
| IfClosure | 0 | 0 | 0 | 1 | `if_closure` open. |
| AuxDef | 0 | 1 | 0 | 27 | `lset` via list membership. |
| AuxRel | 0 | 0 | 1 | 244 | `prefix` on a singleton is inlined in `seqPre`. |
| **Total** | **71** | **21** | **12** | **552** | **656 named declarations** |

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

## Remaining development in dependency order

1. **Language and well-formedness.** Port the eight statement constructors,
   support, register restrictions and program map. Use the public
   [pomset API](../../../Silmaril/Semantics/Pomset/Thms.lean) for strict order
   and labels on the subtype of event IDs in the support. Keep the original
   list for folds. Name equality matters for coalescing and event registers.
   Prove that restricting and extending with the off-support defaults
   preserves the Coq fields. Do not substitute disjoint, all-cross-edges
   `Pomset.concat` or its infinite-left `seq` for PwT sequencing.
   Prove equivalence, substitution by the list θ of read labels and
   λ-consistency. Complete `wf` with reflection of λ-consistency,
   commutation of τ with substitution at external event registers,
   ✓ ⊨ τᴱ tt, strict supported order and off-support defaults. Completeness
   adds tautology of ✓ and each on-support κ. Draft M3a uses ff off support,
   Coq uses tt. Prove any change of convention explicitly.
2. **Relational semantics.** Port SKIP, LETT, FENCE, READ, WRITE, PAR, IFF,
   SEQ and `Semantics α s P → wf P`. Preserve the nonzero expression test
   for IF, same α in both PAR premises, disjoint PAR with right-only τ,
   and union with exact order restrictions and label agreement for SEQ/IF.
   Keep the following differences from draft Def. 9.4 visible.
   * READ requires κ ⊨ Q on support, without equating κ to g ∧ Q.
     Guards mention no event registers. R5 returns κ(E) only when
     **both** acquire ≤ mode and E is empty, otherwise tt. Def. 9.4
     requires κ(E) for acquiring reads irrespective of emptiness.
   * WRITE requires exclusive κ, κ ⊨ M = v on support, invariance of κ
     under event-value substitution, no event registers in M, and
     satisfiability of each on-support M = v. FENCE has at most one
     distinct event. None of these obligations follows from PT closure.
3. **Builder and semantic laws.** For two interpretations at the same α,
   equal labels on overlap and P₁₂ equal to the builder, prove `props` and
   `partial_wf`. Append lists, prefer left labels and take the supplied
   result order. Prove strictness, support and both restriction equalities
   separately. For any well-formed P prove SEQ P P init and SEQ P init P.
   For arbitrary α and statements prove both skip identities and both
   inclusions of Lemma 4.5b, with the **same result P**. Construct intermediate
   witnesses by restricting the final order, including shared IDs. Finally
   prove Lemma 4.6e for any expression and three statements in the Coq
   direction `(if e then A else B) ; C ⊆ if e then (A ; C) else (B ; C)`.
   No converse is claimed in `IfClosure.v`.
4. **Examples and separate paper profiles.** Prove actual membership and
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
