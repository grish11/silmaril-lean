# Pomsets and the denotational semantics of SPARC TSO

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019).
This page tracks which parts of that paper are formalized, in dependency order,
and which reusable APIs each part adds. Statements follow the v4 TeX source.

Import `Silmaril.Semantics.Pomset.Thms` for the pomset API,
`Silmaril.Semantics.SparcTso.Axioms.Thms` for the axiomatic account,
`Silmaril.Semantics.SparcTso.Extension.Thms` for Prop. 2.4 and Cor. 2.5, and
`Silmaril.Semantics.SparcTso.ProgramOrder.Thms` for the language and its
program-order denotation.
[Pomset definitions][pomset-defs] · [Pomset laws][pomset-thms] ·
[Axioms][axioms-defs] · [Checked example][axioms-thms]

## Representation choices

* A `Pomset L` is a concrete strict poset with a labelling. The paper identifies
  pomsets up to label-preserving order isomorphism, and `Pomset.Iso` makes that
  identification explicit. Compositions use `Sum` and `Subtype` carriers, and
  their laws hold up to `Iso`.
* `Pomset.seq` is the paper's sequential composition. It is the left operand when
  that operand is infinite and the concatenation otherwise. `Pomset.concat` is
  the unconditional concatenation. The two have separate laws: `concatAssoc`,
  `concatEmpty` and `emptyConcat` hold for all operands, while `seqAssoc`,
  `seqEmpty`, `emptySeq` and `seqCongr` are proved for `seq` by splitting on
  finiteness of the left operands. `seq` and `concat` agree only on a finite
  left operand (`seqOfFinite`).
* Nothing assumes finiteness except where the paper does. The finite height
  property is stated over each event's predecessor set.
* Language operators are semantic: `VExp.bin f`, `BExp.rel r` and `BExp.conn f`
  carry the function they apply to operand values, standing for the paper's
  open-ended `e₁ ⊙ e₂`. `while` is the constructor `Cmd.whileDo`.
* The `δ`-identification of program orders is the explicit relation
  `SkipEquiv`, not a quotient built into `P_PO`; the sets contain concrete
  pomsets and are meant up to `Iso`. As in the paper's wording, it requires a
  non-empty common `δ`-deletion, so `∅` is related to nothing, itself included.
  Its transitivity is not claimed.
* Global states. The paper's `Σ_PO = Loc ⇀_fin V` are finite partial maps; the
  initial state `σ` of `TsoConsistent` is an arbitrary `Loc → Option Val`. Every
  finite map is one, and axiom Vc reads `σ` only at the location being read, so
  the axioms do not use finiteness. No result here assumes or proves that a
  state is finite. The same convention is planned for the buffered states `Σ`
  of §3.4, whose finiteness the paper also assumes.

## Coverage and dependencies

Status: **done** (checked, no `sorry`) or **open**.

| # | Paper item | Depends on | Lean | Status |
| --- | --- | --- | --- | --- |
| 1 | Def. 2.1 pomset; identification up to isomorphism | — | `Pomset`, `Pomset.Iso`, `Iso.refl/symm/trans` | done |
| 2 | Lower closure, `∥`, `≤`, finite height, linear pomsets | 1 | `lowerClosure`, `Incomparable`, `le`, `FiniteHeight`, `IsLinear` | done |
| 3 | §3.2 sequential and parallel composition, `∅`, restriction, deletion | 1 | `seq`, `concat`, `par`, `empty`, `single`, `restrict`, `delete`, `induced`, `relabel` | done |
| 4 | Laws used implicitly: `∥` comm/assoc/unit; concatenation assoc/unit; congruence | 3 | `parComm`, `parAssoc`, `parEmpty`, `emptyPar`, `parCongr`, `concatAssoc`, `concatEmpty`, `emptyConcat`, `concatCongr` | done |
| 4a | `;` versus concatenation; `;` assoc/unit/congruence for finite and infinite operands | 3 | `seqOfFinite`, `seqOfInfinite`, `seqAssoc`, `seqEmpty`, `emptySeq`, `seqCongr` | done |
| 5 | Finite height preserved by compositions | 2, 3 | `FiniteHeight.of_iso/par/concat/seq/induced/omegaSeq` | done |
| 5a | ω-fold sequential composition (for `I^ω`) | 3 | `omegaConcat`, `omegaSeq` | done |
| 6 | Lists as linear pomsets; linearisations `Lin(P)` | 1 | `ofList`, `isLinear_ofList`, `IsLinearization` | done (defs) |
| 7 | Actions `A_w`, `A_r`, `δ`, `A_b`; Def. 2.2 program order | 2 | `SparcTso.Act`, `Act.IsPo`, `ProgramOrder` | done |
| 8 | Def. 2.3 TSO-consistency, axioms O, Va, Vb, Vc, L, S, F, J | 2, 7 | `AxO` … `AxJ`, `TsoConsistent`, `TsoConsistentSome` | done |
| 9 | §2.2 example `(x:=2→x=2) ∥ (x:=3→x=3)` | 8 | `Example22.tso`, `tso_not_extends`, `lin_extends`, `lin_not_tso` | done |
| 10 | Prop. 2.4 one-step extension of a TSO-consistent order (corrected: `μ_a ≤_T μ_b`; literal form needs finitely many writes under `a`) | 8 | `extend`, `TsoConsistent.extend`, `prop_2_4`, `prop_2_4_literal`, `Prop24Infinite.literal_fails`, `Prop24Gap.not_hyp` | done |
| 11 | Cor. 2.5 finite program orders extend to total TSO-consistent orders (same initial state) | 10 | `cor_2_5`, `exists_total_tsoConsistent`, `StrictOrderExtension.exists_total_extension` | done |
| 12 | §3.1 language: `VExp`, `BExp`, `Cmd` | — | `VExp`, `BExp`, `Cmd` | done |
| 13 | §3.2 program-order denotation `P_PO` (expressions, commands, `while` with `I^ω`) | 3, 12 | `VExp.ppo`, `BExp.ppo`, `BExp.ppoAt`, `unrollPo`, `unrollOmegaPo`, `Cmd.ppo` | done |
| 13a | `P_PO(c)` pomsets are program orders (Def. 2.2) | 7, 13 | `Cmd.ppo_programOrder`, `VExp.ppo_programOrder`, `BExp.ppo_programOrder` | done |
| 14 | `δ`-identification of program orders and its stated examples | 3 | `DeletesSkips`, `SkipEquiv`, `SkipEquiv.symm/refl/of_iso/skip_seq/skip_par/not_empty_right/not_skip_seq_empty` | done |
| 15 | §3.3 buffers `β`, `split`, `⊳` (`seqit`), `P_B`, `P_T`, `P_TSO` | 3, 6, 12 | — | open |
| 16 | §3.3.1 laws of parallel programming (`skip;c ≡ c`, assoc., `if`/`while` unfolding) | 15 | — | open |
| 17 | §3.4 buffered states `Σ`, `≈`, footprints of actions, `⨾`, `⟦Λ⟧*`, `ζ` | 6 | — | open |
| 18 | Def. footprint `⟦P⟧_Λ` (Act/Seq/Par), `Γ(P)` | 6, 17 | — | open |
| 19 | Props. 3.4–3.12, Lemma 3.10, Cors. (SP shape, decomposition, characteristic, differential, read-off values) | 18 | — | open |
| 20 | TSO executions `Exec(P)`, `Exec(p)`; IRIW, Dekker, Peterson | 15, 18 | — | open |
| 21 | §3.5 fences | 15 | — | open |
| 22 | §3.6 infinite executions, phased executions, termination axiom | 20 | — | open |
| 23 | Lemma 4.1 well-balancedness; `U`; `U(P_TSO p) = P_PO p` | 13, 15 | — | open |
| 24 | Lemmas 4.2, 4.3 and Theorem 4.4 soundness of `T` | 8, 19, 23 | — | open |
| 25 | `s(P,L)`, Lemmas 4.5–4.7 and Theorem 4.8 completeness of `T` | 8, 19, 23 | — | open |

## Bridges to existing models

The SC bridge is checked; the others are planned.

* **SC** (done for finite program orders and traces). [`Silmaril.X86.MemoryModel.SparcTsoSC`][sc-thms]
  relates Def. 2.3 to the SC heap step `Silmaril.Memory.SC.Step` (re-exported by
  `Silmaril.X86.MemoryModel.Tso`). The paper describes SC only informally (§1).
  An `SCLinearization P es` lists the events of `P` in the order of an SC trace
  `es` (`load ↦ x = v`, `store ↦ x := v`, `fence ↦ δ`, threads dropped) and
  extends `<_P`.
  * `tsoConsistent_iff_execution`: its position order is TSO-consistent from a total
    heap `h` iff `es` has an SC execution from `h`. Axiom Vb never applies to an
    order that extends `<_P` (`not_axVb`), so every read uses the latest write
    (`execution_iff_readsLatest`).
  * `exists_execution_of_tsoConsistent`: every strict total order that extends a
    finite program order and is TSO-consistent from `h` comes from such a trace.
  * `execution_of_tsoConsistent`: a partial initial state `σ` gives SC executions
    from every total heap extending `σ`. `latestIs_final` describes the final heap.
  * The §2.2 example is checked on both sides. The TSO-consistent order
    `x=2<x:=2<x=3<x:=3`, which does not extend `<_P`, has no SC execution from any
    heap, so TSO-consistent total orders and SC executions differ exactly by the
    linearisation requirement.

  Open: infinite program orders and executions; the `P_PO` denotation of §3.2
  (`Cmd.ppo`), relating `Exec(p)` to SC runs of `p`; the two-thread `Concurrent`
  interface (a linearisation of `ofList l ∥ ofList r` is a `shuffles l r` trace);
  and Track A / TreeSC traces of `Silmaril.Logic.BrookesSC`, whose
  `Concrete.Store.step` is a separate SC store with mutexes and per-cell value
  types (not yet related). Neither the axioms nor `SC.Step` has read-modify-write.
* **Operational FIFO TSO.** Per-thread FIFO buffers in
  `Silmaril.X86.MemoryModel.Tso.State` with `Flush` and `WeakStep` correspond to
  the paper's `split`-based buffer lists. The planned bridge relates linearisations
  of executable TSO pomsets to `Concurrent WeakStep` runs of the same threads.
  The paper's fork and join flushes have no direct counterpart in the two-thread
  `Concurrent` interface.
* **Axiomatic x86-TSO.** `Silmaril.X86.MemoryModel.Axiomatic` uses `rf`/`co`
  candidates; relating it to Def. 2.3 is open.

[pomset-defs]: ../../Silmaril/Semantics/Pomset/Defs.lean
[pomset-thms]: ../../Silmaril/Semantics/Pomset/Thms.lean
[axioms-defs]: ../../Silmaril/Semantics/SparcTso/Axioms/Defs.lean
[axioms-thms]: ../../Silmaril/Semantics/SparcTso/Axioms/Thms.lean
[sc-thms]: ../../Silmaril/X86/MemoryModel/SparcTsoSC/Thms.lean
