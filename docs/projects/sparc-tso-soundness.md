# SPARC TSO soundness of `T` (Kavanagh–Brookes §4.1)

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019),
§4.1 "Soundness": the set `T(P)`, Lemma 4.2 (TeX `lemma:2`), Lemma 4.3
(`lemma:4`) and Theorem 4.4. Statements were checked against the v4 TeX source
(`ms.tex`, SHA-256
`22f790a887172f579a3470f131ba19b3288525fa0bbc2532ebffa98367c56000`).

Import `Silmaril.Semantics.SparcTso.Soundness.Thms`.
[Definitions][defs] · [Theorems][thms]

This page is row 24 of the paper tracker [sparc-tso-pomsets.md](sparc-tso-pomsets.md).
It depends on `U` and `Balancing` (Lemma 4.1's `ω`, rows 23–23a), on the pomset
footprints `FP` and `Gamma` (rows 17–18), and on `Lin` from the executions (row 20).

**Status: partial.** Theorem 4.4 is *not* proved. `soundness_of` and
`soundness_ppo_of` are conditional on the three open obligations below
(`Task.ptsoFlushed`, `Task.lemma42`, `Task.lemma43`), and are not full soundness.

## The candidate order

`T(P) = ⋃_{P' ∈ U⁻¹(P)} {Λ↾A_PO | Λ ∈ Lin(P'), ⟦P'⟧^ζ_Λ ≠ ∅}` is a set of lists.
The paper identifies the entries of `Λ↾A_PO` with the events of `U(P')`: a read or
`δ` with itself, and a buffer write `b` with its global write `ω(b)`.

* `Lin P Λ` is `Λ ∈ Lin(P)` from the execution API
  (`Silmaril.Semantics.SparcTso.Execution`, row 20), and `zeroFp` there is
  `⟦P⟧^ζ_Λ`. `Gamma.pos h e` is the position of `e` in `Λ`.
* `Balancing.img ω` is `ω` on buffer writes and the identity elsewhere.
  `Balancing.rep ω` sends an event of `U(P)` to the event of `P` that stands for it.
  It is injective (`rep_injective`), its image is the set of events labelled in
  `A_PO` (`exists_rep`), and it preserves labels (`label_rep`). So
  `Balancing.candOrder ω (Gamma.pos h)` is exactly the order of the list `Λ↾A_PO`.
* `TsoConsistent.iso` and `isoOrder` transport the order along `U(P') ≅ P` to a
  program order `P ∈ P_PO(p)`.

## Status

| Item | Lean | Status |
| --- | --- | --- |
| `<_T` is a strict total order on `U(P)`; axiom O | `candOrder_irrefl`, `candOrder_trans`, `candOrder_total`, `candOrder_axO` | done |
| Axioms L and S | `candOrder_axL`, `candOrder_axS` | done |
| Axioms F and J, from `ForkFlushed` and `JoinFlushed` | `candOrder_axF`, `candOrder_axJ` | done (conditional on the flushing properties) |
| Axiom V: choice of the Va, Vb or Vc witness | `candOrder_axV` | done (conditional on the three value equations) |
| Def. 2.3 invariant under isomorphism | `TsoConsistent.iso` | done |
| Regression: `x̄:=1 → x:=1` has a flushed `ω` and a TSO-consistent candidate order | `SoundnessExamples.flush_tsoConsistent` | done |
| Theorem 4.4 | `soundness_of`, `soundness_ppo_of` | conditional on the tasks below |
| Lemma 4.2 (restricted to `x̄`) | `Task.lemma42` | open |
| Lemma 4.3 | `Task.lemma43` | open |
| Vc step (paper: Prop. 3.15), for the actual footprint `FP` | `Task.readInitial_holds` (induction on `FP`, with `FP.final_glob` and the frame lemma `buf_final_none`) | done |
| Flushing properties of an `ω` for finite `P_TSO` pomsets (existence of `ω` is `Lemma41.wellBalanced_of_finite`) | `Task.ptsoFlushed` | open |

All checked results use only `propext`, `Classical.choice` and `Quot.sound`.

## Open obligations

* **`Task.ptsoFlushed`.** Every finite `P ∈ P_TSO(p)` has an `ω` that satisfies
  `Balancing.Flushed`. Some `ω` exists by `Lemma41.wellBalanced_of_finite` (row
  23a); its uniqueness is open, so the properties must be proved for the `ω` that
  the `Pairing` induction builds, or for every `ω`:
  * `ForkFlushed`: a buffer write below two incomparable events is flushed below
    both.
  * `JoinFlushed`: a buffer write `b` with `b ∥ a` and `b, a < c` is flushed
    below `c`.
  * `ReadComparable`: the flush of a buffer write below a read is comparable with
    that read.

  The paper uses the first two in its proofs of F and J ("by the definition of TSO
  pomsets for parallel compositions") and the third in Vb, where it infers
  `r <_P ω(b)` from `r <_Λ ω(b)`. They follow from the fork and join clauses,
  which flush the whole buffer and require empty buffers at the join. The path is
  to strengthen the `Pairing P L L'` invariant of
  `Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Pairing` by three clauses and redo
  its induction on phrases: the flush of every source (an entry of `L` or a buffer
  write of `P`) that lands in `P` is `<_P`-comparable with every event above the
  source; a buffer write below two incomparable events of `P` is flushed in `P`
  below both; and one incomparable to an event below some `c` is flushed below `c`.
* **`Task.lemma42`, `Task.lemma43`.** These are footprint facts
  about `(σ,τ) ∈ ⟦P⟧^ζ_Λ`. Unlike the Vc step, they need the buffer count at the
  read, i.e. the differential law `τ[x̄] = σ[x̄] + b_x − g_x` (Prop. 3.11) for the
  part of the derivation before the read. The paper proves Lemmas 4.2 and 4.3 from the
  characteristic and differential (Props. 3.10, 3.11, Cor. 3.12, Lemma 3.13) after
  reducing to linear `P` (Props. 3.6, 3.8).

## Notes on the statements

* **Quantifiers.** The paper's `T(P)` ranges over all `P' ∈ U⁻¹(P)` under the
  standing assumption of §4.1 that TSO pomsets are well-balanced, and its proof of
  F appeals to the definition of `P_TSO`. Here `P'` ranges over the finite pomsets
  of `P_TSO(p)`, and `ω` is part of the data, because the identification of
  `Λ↾A_PO` with `U(P')` depends on it. `soundness_ppo_of` returns the program order
  `Q ∈ P_PO(p)` with `U(P') ≅ Q` given by `Cmd.unbuffer_ptso`.
* **Initial state.** `TsoConsistent` takes `σ : Loc → Option Val`. The theorem
  uses the global part `x ↦ σ(x)` of the footstep's initial state. Footstep states
  are finite (`FP.finite`), so this is a finite state, as Def. 2.3 requires.
* **Lemma 4.2's hypothesis.** As printed, it asks `ω(b) <_P r` for every buffer
  write `b <_P r`, whatever its location. The proof of axiom Va only establishes it
  for buffer writes to `x`, and the proof of Lemma 4.2 uses only the characteristic
  of `x`. `Task.lemma42` therefore asks it only for writes to `x`. The lemma's other
  hypothesis, that the global writes to `x` in `⌊r⌋_P` lie in `⌊w⌋_Λ`, follows from
  the maximality of `w` because `Λ` extends `<_P`, and is omitted.
* **Axiom Vc.** The paper derives Vc from Prop. 3.15. Item (1) there is stated for
  `<_P`-minimal reads and for `Λ` with no buffer write to `x̄` before the read.
  Another thread can buffer a write to `x` before the read, so `Task.readInitial`
  states the step directly: a read with no global write to `x` before it in `Λ`
  and no buffer write to `x` below it in `<_P` reads `σ(x)`.
* **Axioms F and J for `δ`.** The paper treats the case where `α₁` is a read
  "by L". The same argument covers `α₁ = δ`.

[defs]: ../../Silmaril/Semantics/SparcTso/Soundness/Defs.lean
[thms]: ../../Silmaril/Semantics/SparcTso/Soundness/Thms.lean
