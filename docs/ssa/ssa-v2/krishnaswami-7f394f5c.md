# Standard SC uniformity on runs and segments

Neel Krishnaswami wrote SSA-v2 through
`7f394f5c8c21de5007736dc2c4e6437b224cf017`. See the [notice][notice]
for attribution and permission.

## Which theorem should I use?

| Goal | Entry point | Scope |
| --- | --- | --- |
| Soundness on runs | [RunSoundness][sound] | Standard SC derivations and equations, and RA safety via SC. Both flags allow `.fixUnif`. Level results exclude `.roInvTot` at false. |
| Thread-by-thread soundness | [SC segment theorems][segapps], [RA context theorem][raseg] | True flag, with acquisition, effect-transfer and determinacy guards. |
| Uniformity of loops | [`unif_std`][unif] and [`unif_std_seg`][seg] | Two standard SC equalities. Generic models still need hypotheses. |
| Forward simulation | [S3 matches](#what-s3-matches) and [S4 preservation](#s4-ledger-at-the-pin) | Revised invariant and explicit guards. All sixteen S4 leaves are proved. |

For `prog3`, use [the earlier unconditional theorem][prog].
The [level variant](#incompatible-premises-for-prog3) has inconsistent premises.

## Imports and names

Use [`Silmaril.SSA.Krishnaswami7f394f5c.Thms`][root] to freeze these
exports. [`Silmaril.SSA.KrishnaswamiCurrent.Thms`][current] follows
the cumulative releases. Both are opt-in. The [stage edition
`76b54c82`][previous], the [split edition `f590ad4c`][split] and
[earlier releases][coverage] retain their names. Independent
[StageLink](comparisons/stage-link.md) and [StageBatch](comparisons/stage-batch.md)
remain separate imports.

For smaller imports, append one of these paths to
`Silmaril.SSA.Krishnaswami7f394f5c.`. The new declarations are in
`SSA.V7f394f5c.SC.Pool`, `SSA.V7f394f5c.SC.Std` or `SSA.V7f394f5c.RAV`.

| Import suffix | Main declarations |
| --- | --- |
| [`Thread.PoolLazyFwd.Defs`][fwd] | `CpReason`, `CpRk`, `CpShR`, `FwdAtW`, `FwdAt`, `LzStepTo`, `MvRec` |
| [`Thread.PoolLazyFwdStep.Thms`][step], [`Thread.PoolLazyFwdMove.Thms`][move] | `fwdStepOk`, `fwdMoveOk` |
| [`Comparison.Thms`][bridge] | Silmaril's six implications between editions |
| [`Stage.Thms`][stage] | Krishnaswami's `s4KeepOk` and Silmaril's `fwdRunOk` |
| [`Std.UnifHalves.Thms`][std] | `unif_std_of_run`, `unif_std_of_keep`, Silmaril's `unif_std_of_forward_runs` |
| [`Std.UnifStd.Thms`][unif], [`Std.UnifStdSeg.Thms`][seg] | `unif_std`, `unif_std_seg` |

## Which earlier premises failed?

In §4.15 of `notes/concurrent/refinement.md`, Krishnaswami reports
runs refuting general (I4) preservation and `S4KeepOk` **as stated
at `76b54c82`**. One free copy could justify itself, or two copies
could justify each other. There is a second failure even if that
dependency test is repaired. A lock and a stopped thread can have
the same name. A handle at that name makes the old exclusion of
all token names fail on the empty take chain, even without a lock
cell there (part 17). See the [earlier corrections][corrections].
These are arguments in the notes. This edition contains no kernel
refutation of either preservation statement or of uniformity.

Three changes have different effects.

* The strong state requires an inductive `CpReason` for each nonprivate
  free copy. Follow the `cell` constructors to a `name` constructor
  where the release mentions a dark name. A cycle alone cannot build
  this finite proof.
* In the weak state one rank `ρ : 𝔸 → ℕ` works for all the required
  shares. A witness is a non-environment slot holding the cell. If it
  is another nonprivate free lock slot, its rank is **strictly greater**.
  Cycles of chosen witnesses of this kind are impossible. This imposes
  no acyclicity condition on arbitrary cell references.
* [`NoExp`][inv] checks the lock-cell domain after every raw take chain
  from the specified product, at the renamed nonprivate, unheld copy.
  The older test also excluded handles and run tokens. Consequently
  `NoExp.of_previous` goes from **old to new**.

Here is the rank check for a proposed self-witness. It does not assert
existence of a state satisfying the rest of either invariant.

```lean
module
import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Defs

namespace SSA.V7f394f5c.SC.Pool
open _root_.SSA.Pool Nom SepAlg

example {𝔸 W Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸]
    [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {S : ActSig}
    (σ : Cfg 𝔸 S W Fml X) (P : Finset 𝔸) (ρ : 𝔸 → ℕ)
    (ℓ : 𝔸) {R : Fml} {p : Part 𝔸 W Fml}
    (free : σ.lk.val ℓ = some (R, .free p)) (outside : ℓ ∉ P) :
    ¬ CpRk σ P ρ ℓ (.lock ℓ) := by
  intro witness
  exact Nat.lt_irrefl (ρ ℓ) (witness ℓ R p rfl free outside)

end SSA.V7f394f5c.SC.Pool
```

## What S3 matches

Both theorems take the earlier [`FwdHyp`][old-fwd] and a new strong
starting relation. The step theorem needs a real step, `CopyKept`,
`SafeActs` and the output condition. The move theorem needs the
environment and pool moves, fits before and after, freshness, the
copy and free-name tests for the environment and transfers, privacy
of a stopping thread, the result predicate and the three output and
nonemptiness guards. The [client][client] applies each theorem under
its guards and derives the corresponding earlier conclusion.

A matching move preserves the mark and admits a finite unmarked
tail. `LzStepTo` records label and table-change facts on **each**
transition. `MvRec` records the prediction link, growth of the private
set, the thread-domain alternatives and two conditional facts about
entries in the renamed own tables. The latter require `ek`. For
`FwdMoveOk` this means an underlying environment reading or a
continuation. A pair can have both a thread and an environment
reading. An arbitrary thread answer need not satisfy the own-table
conditions. The proof takes the environment answer when that
reading is available.

[Silmaril's bridges][bridge] project `ShClause`, `FwdAtW`, `FwdAt`,
`FwdMoveToW` and `FwdMoveTo` to their predecessors. For the moves,
the mark, tail and renaming agreement survive. `PreLink.mono_dr`
weakens the new link to the old one. The bridges
neither lift an old starting state to a new one nor establish S3
guards along a run.

## S4 ledger at the pin

[Krishnaswami's Lean reduction][tree] has **sixteen** premises.
**All sixteen are proved.** [`s4KeepOk`][close] assembles them.
Silmaril's [`fwdRunOk`][stage] derives guarded progress.
`S4KeepOk` itself is an implication guarded by `FwdHyp`, `PEHyp`,
`GivenChainOk`, S3, `UnifHypR`, the body comparison and the
result condition. The theorem retains all those guards.

| Leaves | Status and proof |
| --- | --- |
| `S4FirstFrOk`, `S4FirstDkOk`, `S4FirstCutOk` | Initial frame, name conditions and cut proved. |
| `S4StepCopyOk`, `S4StepFrOk` | Copies and step frame proved. |
| `S4MoveHypOk`, `S4BegsFrOk`, `S4MoveFrOk` | Move guards, beginning of rounds and the move at a ready list proved. |
| `S4CutOk` | [Both cut conditions preserved][cut]. |
| `S4DkI3Ok`, `S4DkI4Ok`, `S4DkI5Ok`, `S4DkI6Ok` | [All four assembled][close]. |
| `S4DkPrivOk`, `S4DkPreOk` | Privacy and prediction names proved. |
| `S4DkI2Ok` | Proved by `s4DkI2` using [`i2StageKnOk`][kn], [`i2BeginOk`][begin] and `s4DkI2Ok''`. |

### How the last gap closed

For **every** `S4Ctx … .cont …`, [`I2StageKnOk`][known] asserts

`∀ b ∈ pre', θ'⁻¹ b.2 ∈ u.1`.

Here `pre'` and `θ'` are the predictions and renaming **after**
the transition. `u.1` is the known-name set of the loop pool
**before** it. The [client][client] spells out this quantifier and
derives both `S4KeepOk` and `FwdRunOk`. The context includes the
stage hypotheses, forward relations on both ends, the earlier
invariant, the transition, the later frame and the elementary link.

At `31b0f126` fifteen leaves were proved. The missing fact was
about a stand-in of the stage at a continuation. A name known on
the real side in `r.1` need not be known earlier in `u.1`. In the
other beginning case `n ∉ sd` is also needed. `NotGiven` alone
does not supply that exclusion.

At `0ac54b9fbe2efabd3a27a2e0a4b6390e5145c155` Krishnaswami
strengthens the field [`MvRec.link`][fwd] to
`PreLink θ pre pre' start (D ∩ lb.names) Dl`. This uses the
**earlier** renaming `θ`. The real pool at a continuation has
a result, so there were no stand-ins. Each new pair has a real
name in the move label. The later renaming agrees there.
[`i2k_stage_out`][kn] identifies the returned value, part and
token in the reading. Their supports and the thread name belong
to the reading's known set, which is included in `u.1`.
This proves the displayed inclusion for every qualifying endpoint.
It does not discharge the statement with the older, weaker record.

### What changed since the intermediate reduction?

At `d73d51bf` six of thirteen leaves had proofs. Substitution of
the available reductions still required eleven premises. In
particular, the primed carry theorems needed two conditions omitted
from the frame, while (I4) needed the unprimed carry propositions.

* The [frame reduction][mf] now separates beginning rounds from
  moving at a ready list. The intervening invariant is supplied
  at the extended list. The continuation names the principal
  thread. The beginning relation ties the new round to the result.
* [`S4At`][inv] now extends the frame, the name conditions and
  `S4Cut`. Its cut records `S4TokIn` (token names belong to the
  pool or outbox) and `S4RestCut` (at each cut the two later rests
  join to a subpart of the earlier outer rest). Entry and
  preservation of the cut are proved. [(I4)][i4] now consumes
  **primed** carry proofs. There is no outstanding carry premise.
* [(I3)][i3] still uses step darkness, the move side and the
  beginning condition. All three now have proofs. A step link
  alone still does not supply darkness.
* The [command history][pins] contains five intermediate removals.
  `4672f138` retires `MFBegsOk` at the frame split. `8b299573`
  retires `I3BeginOk'`, `i3BeginOk'`, `S4CarryOk` and
  `S4CarryKOk`. The revised beginning and primed carry statements
  have their own hypotheses. Silmaril preserves all earlier owners,
  including [eight names later withdrawn upstream][retired].

## What follows for uniformity?

[`FwdRunOk`][run] asks for some strengthening of the starting
relation with entry and matching progress. `S4KeepOk` is sufficient
and requires preservation of a particular invariant at **every**
qualifying matching endpoint. Failure of one such invariant does
not exclude a different choice of witnesses.

The [earlier standard backward stages][previous] remain proved.
In the [standard SC heap instantiation][std], `unif_std_of_run`
takes both a move and a run premise. `unif_std_of_forward_runs`
supplies the move theorem for `Heap.dom`. Its run premise still
quantifies over **all** indicated positive rounds, loop data,
environments, ownership functions, known names and markings.
`unif_std_of_keep` instead assumes preservation at those instances.
At `0ac54b9f`, Krishnaswami applies this last implication to
`s4KeepOk` at **each** instance, including `Tree.rounds c (m + 1)`
and `Tree.rounds c' (m + 1)` for every natural `m`.

[`unif_std`][unif] proves `(poolEqRuns 𝔸).Unif` for
`𝔸 : Type` with decidable equality and infinitely many names.
There is no external uniformity assumption. The definition of
`Unif` still quantifies over supported maps, bodies and assertions,
compatibility with starts, validity of both bodies and the commuting
square for the rounds. The map need not retain names. The result
concerns the designated SC heap and its equality on runs.

At the pin [`unif_std_seg`][seg] also proves
`(SSA.RunOrder.SC.Std.poolEq 𝔸).Unif` for the same name types.
The [proof][segproof] turns thread-by-thread safety of the bodies
into validity on runs, uses `unif_std` for equality of the loops
and proves safety of each loop by `SafeDRev.dagger`. Neither result
establishes uniformity for arbitrary thread models or an
independent RA equality.

## Standard soundness

At `0ac54b9f` the standard results still took a proof of uniformity.
Krishnaswami removed that premise from 34 run theorems at
`81c9d6e7`. **29 survive** at this pin. Silmaril supplies
`unif_std` to the earlier public proofs. The generic rule sets
and judgements keep their meanings. Each theorem retains its other
premises, including law and rule restrictions where present.

| Standard result under `SSA.V7f394f5c` | Meaning |
| --- | --- |
| [`SC.Std.CDerOn.sound_std`, `SC.Std.CEq.sound_std`][tot] | Soundness of derivations, including equations at either flag. Total judgments use hereditary validity. |
| [`RAV.sound_ra_std`][ra] | Safety for RA through erasure, using the **SC** equality on runs. |
| [`SC.Std.CDerOn.sound_std_lvl`][lvl], [`RAV.sound_ra_std_lvl`][ralvl] | The level reading requires `¬ R false .roInvTot` before the derivation. |
| [Standard context equivalence][holes], [closed RA programs][adequacy] | Each conclusion retains its displayed hypotheses on the input, program or derivation. |

The [separate Silmaril companion][sound] exposes the first five
specializations under `SSA.RunSoundness`. Import
`Silmaril.SSA.RunSoundness.Thms` explicitly. Its proofs apply the
earlier guarded theorem to `fun _ _ => SSA.V7f394f5c.SC.Std.unif_std`.
The [closed client][runclient] uses `.top`, `.reflLab` and a final
`.fixUnif` for both flags. It checks all five conclusions, including
the two level results with an explicit exclusion of `.roInvTot`.

### Thread-by-thread applications

At `7f394f5c` another 14 statements use `unif_std_seg`.
The [13 SC applications][segapps] and [`RAV.ctxEq_thr_std`][raseg]
exclude `.acquire1` at both flags and `.eqEffectReg`, `.eqEffectLab`
at true. If `.det` is admitted at true they require
`(poolEq 𝔸).DetSound (effSem 𝔸)`. Check the displayed types for
additional hypotheses on contexts and thread laws. The
[segment client][segclient] applies `CEq.sound_std_seg` to the same
closed `.fixUnif` derivation at **true**. Its rule set omits
`.det`, so the determinacy implication holds by exclusion.

### Incompatible premises for prog3

The inherited [`prog3_ctxEq_ofLaws_lvl`][holes] asks for
`¬ R false .roInvTot` and `∀ b c, CRule.NoDet c → R b c`.
Since `CRule.NoDet .roInvTot` holds, no such rule set exists.
The [client][client] proves the contradiction without axioms
and obtains the same context equality with `exit7` from
[`SSA.V029ee33c.SC.Std.prog3_ctxEq`][prog] without either premise.

### Earlier names withdrawn upstream

The [retirement table][retired] gives the exact retained owner and
a current counterpart for each of eight withdrawn theorems. Five
had changed at `81c9d6e7`. Silmaril retains their previously released
types, including all exclusions. For derivations use `sound_std`
or `sound_ra_std`. For closed programs see
`run_tripleTotal_below_std`, `run_triple_std` and
`run_tripleTotal_std`. Each counterpart has its own statement.

## Coverage and replay

The [single-parent history][pins] adds 63 commits and 28 new Lean
trees after `76b54c82`. It includes `3c0834ed`, `d73d51bf`,
`31b0f126`, `0ac54b9f` and `81c9d6e7`. The [input delta][inputs]
has 57 additions, 94 edits and one deletion (`RA/SoundUnifFalse`).
The two commits after `81c9d6e7` add two inputs, edit 27 and delete
one. The new application modules keep the definitions of the
equalities independent of the uniformity proofs.

The [command index][names] lists 592 additions, 124 directly changed
earlier commands and 251 dependents in 185 source modules. The full
compiler comparison reconstructs this set from types, definition
values, inductive data and reductions. Unchanged APIs reuse their
earlier owners. Silmaril separates 721 theorem bodies from their
headers and keeps 43 short specializations inline. The start proof
applies the preceding `fwdStartOk`. Since the initial lock table is
empty, rank zero suffices and the new reason condition is vacuous.

| Original import | SSA modules | Constant entries | Theorems | Distinct ranged names | Definition values | All compared occurrences |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `76b54c82` | 1,147 | 41,398 | 26,527 | 22,700 | 3,565 | 23,375 |
| `7f394f5c` | 1,203 | 42,212 | 27,191 | 23,296 | 3,660 | 23,971 |

Each comparison includes eight repeated occurrences, 228 rule
declarations and 439 additional helpers. The net increase of 596 ranged
names includes twelve children of `CpReason`, `MvRec`, `S4Cut` and `S4At`. A separate
[generated-name inventory][children] checks 205 identities under 15
types, including 16 recursors. The two inventories overlap. The
`CpReason.congr_simp` proof is hidden in the flush implementation.

The pinned Silmaril closure covers 9,565 SSA modules and
157,209 constant entries, including 115,376 theorems. In both orders
the test compares all 83,688 earlier effective public names and
owners across 5,723 public modules. It also checks 132,671 distinct
earlier records including hidden bodies, with the same relative
order of the earlier modules on both sides. See the [compiler fingerprints][counts]
and [scoped replay instructions][tests] for the transitive axiom
and fresh kernel checks. The full original comparisons cover the
two endpoints. Intermediate commits have tree, parent and scoped command checks.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thms.lean
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[previous]: krishnaswami-76b54c82.md
[split]: krishnaswami-f590ad4c.md
[coverage]: current.md
[corrections]: stage-history.md
[old-fwd]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyFwd/Defs.lean
[fwd]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyFwd/Defs.lean
[step]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyFwdStep/Thms.lean
[move]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyFwdMove/Thms.lean
[bridge]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Comparison/Thms.lean
[stage]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Stage/Thms.lean
[std]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifHalves/Thms.lean
[inv]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4Inv/Defs.lean
[run]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4/Defs.lean
[tree]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4K/Thms.lean
[i3]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KI3/Thms.lean
[i4]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KI4/Thms.lean
[mf]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KMoveFr/Thms.lean
[close]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KClose/Thms.lean
[known]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KI2Begin/Defs.lean
[begin]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KI2Begin/Thms.lean
[cut]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KCutK/Thms.lean
[client]: ../../../tests/ssa/cumulative/RankClient.lean
[pins]: ../../../tests/ssa/cumulative/rank-pins.tsv
[inputs]: ../../../tests/ssa/cumulative/rank-inputs.tsv
[names]: ../../../tests/ssa/cumulative/rank-names.tsv
[children]: ../../../tests/ssa/cumulative/rank-generated.tsv
[counts]: ../../../tests/ssa/cumulative/rank-inventories.tsv
[tests]: ../../../tests/ssa/cumulative/README.md#ranked-copies

[kn]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KI2Kn/Thms.lean
[unif]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStd/Thms.lean
[tot]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/TotCl/Thms.lean
[ra]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/SafetyRunsTotCl/Thms.lean
[lvl]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/DetConv/Thms.lean
[ralvl]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/SafetyRunsErase/Thms.lean
[holes]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/EqPoolHolesRuns/Thms.lean
[adequacy]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/AdequacyRuns/Thms.lean
[sound]: ../../../Silmaril/SSA/RunSoundness/Thms.lean
[runclient]: ../../../tests/ssa/cumulative/RunClient.lean

[seg]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStdSeg/Thms.lean
[segproof]: ../../../Silmaril/Proofs/SSA/Krishnaswami7f394f5c/Std/UnifStdSeg.lean
[segapps]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/EqPoolThrSeg/Thms.lean
[raseg]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/Adequacy/Thms.lean
[segclient]: ../../../tests/ssa/cumulative/SegmentClient.lean
[prog]: ../../../Silmaril/SSA/KrishnaswamiRoTot/SC/Std/EqPoolHolesRuns/Thms.lean
[retired]: ../../../tests/ssa/cumulative/rank-retired.tsv
