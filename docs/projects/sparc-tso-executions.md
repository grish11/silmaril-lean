# SPARC TSO executions (Kavanagh–Brookes §3.4, §3.6)

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019),
§3.4 subsection "Executions" and §3.6 "Infinite executions". Statements were
checked against the v4 TeX source (`ms.tex`, SHA-256
`22f790a887172f579a3470f131ba19b3288525fa0bbc2532ebffa98367c56000`; e-print
archive SHA-256
`08a59a1535434b2432e211e411a96a15bae7f5c0a374a76df73d1f2d2a79d2c6`), lines
892–936 (executions and examples) and 948–985 (§3.6).

The overall paper tracker is [sparc-tso-pomsets.md](sparc-tso-pomsets.md)
(rows 20 and 22a point here). Footprints are on
[sparc-tso-footprints.md](sparc-tso-footprints.md). Import
`Silmaril.Semantics.SparcTso.Execution.Thms`.
[Definitions][defs] · [Theorems][thms]

## Definitions

| Paper | Lean |
| --- | --- |
| `⟦P⟧⁰_Λ = {(σ,τ) ∈ ⟦P⟧_Λ \| ζ(σ) ∧ ζ(τ)}` | `zeroFp P Λ` |
| `Λ ∈ Lin(P)` | `Lin P Λ` (`Gamma P Λ` with no foreign write) |
| `σ' ⊆ σ` | `BState.Sub σ' σ` (graph inclusion) |
| `Exec(P) = {(σ, [σ\|τ]) \| Λ ∈ Lin(P), (σ',τ) ∈ ⟦P⟧⁰_Λ, σ' ⊆ σ}` | `Exec P` |
| `Exec(p) = ⋃_{P ∈ P_TSO(p)} Exec(P)` | `Cmd.exec p`; `FCmd.exec p` with fences (§3.5) |
| TSO executable | `Executable P`, `Cmd.Executable p` |

`Exec` reuses `FP`, `Gamma` and `Slot` from
`Silmaril.Semantics.SparcTso.PomsetFootprint` and `Cmd.ptso` from
`Silmaril.Semantics.SparcTso.Buffered`. Nothing about footprints is assumed.

## Representation choices

* **Linearisations, not environments.** The paper's `Exec(P)` quantifies over
  `Λ ∈ Lin(P)`. This is a linearisation of `P` alone, and only the recursive
  `Par` rule introduces foreign writes. `Lin P Λ` is `Gamma P Λ` together with
  "no entry is `inr w`". Event identity is kept as in `Gamma`.
* **State conditions.** The definition has these conditions:
  * `σ` ranges over `Σ`, so `Exec` requires `σ.Finite`.
  * Empty buffers are required of the minimal fragment `σ'` and of the effect `τ`
    (`zeroFp`), not of `σ`.
  * `σ' ⊆ σ` is graph inclusion.
  * The result is `[σ|τ]` (`BState.upd`).

  Consequences:
  * `Exec.finite`: both states are finite.
  * `Exec.zeta`: if `ζ(σ)`, then `ζ([σ|τ])`.
  * `Exec.upd_snd`: `[σ|σ'] = σ'` for `(σ,σ') ∈ Exec(P)`.
* **Finite pomsets.** `Exec(P)` is defined for finite `P` in the paper. `Lin(P)`
  is empty for infinite `P`, so `Exec P = ∅` there (`Exec.finite_events`). This is
  only a convention for infinite `P`. The paper treats infinite pomsets with the
  separate phased executions of §3.6. `Cmd.exec p` therefore collects the
  executions of the finite TSO pomsets of `p`.

## Coverage

Status: **done** (checked, no `sorry`), **blocked** (needs the listed
dependency), **open**.

| # | Paper item | Lean | Status |
| --- | --- | --- | --- |
| X1 | `⟦P⟧⁰_Λ`, `Exec(P)`, `Exec(p)`, TSO executable | `zeroFp`, `Lin`, `BState.Sub`, `Exec`, `Executable`, `Cmd.exec`, `Cmd.Executable`, `FCmd.exec`, `Exec.mem_iff`, `Cmd.mem_exec_iff` | done |
| X2 | Basic laws of executions; well-defined up to isomorphism; `⊇` of Cor. 3.7 for chains; composition along `;` | `Exec.seq`, `Exec.concat`, `FP.concat`, `Lin.concat`, `Lin.iff_pairwise`, `Exec.of_chain`, `FP.of_chain`, `chainFp`, `chainEnv`, `Lin.gamma`, `Lin.finite`, `Lin.iso`, `Exec.iso`, `lin_of_pairwise`, `Exec.finite_events`, `Exec.finite`, `Exec.zeta`, `Exec.upd_snd`, `FP.buf_isSome`, `Exec.buf_eq_zero` | done |
| X3 | Dekker fails under TSO: the second Dekker TSO pomset of §3.3 is executable from `x = y = 0` (with `Λ` such that `y=0 < y:=1`, `x=0 < x:=1`, by `Par` then `Seq`) | `ExecutionExamples.dekker₂`, `dekkerΛ`, `allAt`, `dekker_lin`, `dekker_fp`, `dekker_exec`, `dekker_executable`, `dekker_final` | done (pomset level) |
| X4 | IRIW: the pomset `x̄:=1→x:=1 ∥ ȳ:=1→y:=1 ∥ x=1→y=0 ∥ y=1→x=0` is not executable | `read_env`, `iriw_reader` (reader contradiction, in `Litmus.Thms`) | groundwork done; assembly blocked: F13a |
| X5 | Peterson: `x̄:=1→x:=1→x=2 ∥ x̄:=2→x:=2→x=1` is not executable; intended initial state is not vacuous | `peterson_chain` (thread contradiction); `ExecutionExamples.petersonOk_exec` (a Peterson-shaped pomset executes from `[x:0, x̄:v₀]`) | groundwork done; assembly blocked: F13a |
| X6 | Peterson reduction: `x̄:=v → x=v' → x:=v` in a command's TSO pomset forces `v = v'` | — | open (§3.3 only) |
| X7 | Program-level statements: `Exec(dekker) ∋ (σ₀, σ)` with `z = w = 1`; IRIW and Peterson for the programs | `BExp.rel_pt_flush` | Dekker: not derivable from the printed clauses (see the note on relational tests); IRIW, Peterson: open |
| X8 | §3.6 phased executions instantiated with `Exec` | `TsoPhasedFrom`, `TsoPhasedSeq`, `Phased.validPhase_exec_iff`, `Phased.chain_exec_next` | done (instantiation); items 1–4 open |

Not in scope here: soundness and completeness (§4).

### Exact dependencies of the blocked rows

Row numbers `F…` refer to [sparc-tso-footprints.md](sparc-tso-footprints.md).
They belong to the footprint development and are not reproved here.

* **X4 and X5 (non-executability)** need the `⊆` (inversion) halves of the
  decomposition results for `⟦P⟧_Λ` (row F13a):
  * Prop. 3.8, `⟦P₁ ∥ ⋯ ∥ Pₙ⟧_Λ = ⟦P₁⟧_{Λ₁} ∥ ⋯ ∥ ⟦Pₙ⟧_{Λₙ}` with `Λᵢ` given by
    `Slot.parProj`. In particular, every footstep of a parallel composition of
    chains comes from `Par` along its components.
  * Cor. 3.7, `⟦λ₁;⋯;λₙ⟧_Λ = ⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*`, with
    the `⊆` direction for chains.
  * Prop. 3.5 (SP shape, row F13, done) is not needed: both pomsets are
    parallel compositions of chains.

  The litmus proofs need these in the following form. The names are placeholders
  for whatever the footprint development publishes.
  * *Component inversion.* Let `P` be finite and `D` a union of connected
    components of `<_P`: no `D`-event is comparable with a non-`D` event, as in
    `FP.par`. Then every `s ∈ FP P Λ s` arises from `FP.par` at that `D`:
    `s = (σ₁ ∪ σ₂, τ₁ ∪ τ₂)`, where `(σ₁, τ₁)` and `(σ₂, τ₂)` are footsteps of
    `P↾D` and `P↾¬D` under `Λ.filterMap (Slot.parProj D)` and its complement,
    all four states satisfy `ζ`, and `σ₁ ⇑ σ₂`. The statement must hold for
    *every* such `D`, not just the cut a given derivation happened to use.
    IRIW's four threads would otherwise need re-association (`pomsetFp_par_assoc`
    is on `main`).
  * *Chain inversion.* Let `P` be linear, listed by `es` (`Pairwise P.lt`,
    covering), and let `Λ = E₀;{e₁};E₁;⋯;{eₙ};Eₙ` with foreign writes `Eᵢ`. Then
    `FP P Λ ⊆ ⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*`. This is the converse of
    `FP.of_chain`. #7811 already gives the outer
    `⟦E₀⟧* ◁ – ◁ ⟦E₁⟧*` (`pomsetFp_env`).

  Given these, the remaining steps are finite set-level computations in this
  module. They need nothing more from the footprint development:
  * **Peterson.** Take `Λ ∈ Lin(P)`. By symmetry, `x:=1 <_Λ x:=2`. Component
    inversion at `D` = the first row puts the foreign write `x:=1` before
    `x:=2` in `Λ₂`. Chain inversion reduces to footsteps of
    `⟦E₀⟧* ◁ ⟦x̄:=2⟧ ◁ ⟦E₁⟧* ◁ ⟦x:=2⟧ ◁ ⟦x=1⟧` with an empty-buffer requirement.
    `ζ` forces `x̄:2₁`, so `x:=2` leaves `x:2, x̄:v₀`, and `⟦x=1⟧` then needs
    `x:1` or `x̄:1ₙ₊₁`. Both contradict the `◁` side condition. This is the
    paper's `{([x:0],[x:2])} ◁ ⟦x=1⟧ = ∅`, without fixing the initial value.
  * **IRIW.** By symmetry, `x:=1 <_Λ y:=1`. Component inversion isolates the
    fourth thread `y=1 → x=0` under `Λ₄`, whose foreign writes are `x:=1, y:=1`
    in that order. The read `y=1` with an empty buffer must follow `y:=1`, hence
    `x:=1`. The read `x=0` comes later still, with no buffered `x`, and
    contradicts `x:1`.
* **Exec interface stability.** `Exec`, `Lin`, `zeroFp`, `BState.Sub`,
  `Cmd.exec`/`FCmd.exec` and the laws in `Execution.Thms` are the interface for
  the FIFO/SC bridges and for §4. The litmus work adds theorems only; it does not
  change these definitions. Any change goes through a separate pull request that
  names those consumers.
* **X7 (programs)** no longer waits on isomorphism invariance. Row F12a
  (`FP.iso_iff`, `Gamma.iso_iff`) is done, and `Exec.iso` transports executions
  along `Pomset.Iso`, so `Cmd.ptso`'s concrete `Sum`/`Subtype` carriers can be
  exchanged for simple ones. What remains:
  * Exhibiting the members of `P_TSO(p)` with explicit isomorphisms.
  * A treatment of `δ`, because TSO pomsets contain `δ` events that the paper's
    displays omit (see the notes below). For a single pomset, `δ` events are
    harmless: `⟦δ⟧` is the unit of `◁`, and the chain helper handles them.
  * For Peterson, rows X5 and X6 and a case analysis over `P_TSO(p)`.

The positive Dekker example needs only the `⊇` half of Cor. 3.7 for chains. It is
published as `FP.of_chain` (with `chainFp`, `chainEnv`) in `Execution.Thms`, at the
request of the FIFO bridge (#7800 discussion). It should be superseded by the
footprint development's Cor. 3.7 once that lands; `FP.of_chain` then becomes a
corollary with the same statement.

### §3.6 (row X8)

The phased executions of §3.6 are formalized over an abstract finite execution
relation in `Silmaril.Semantics.SparcTso.Phased` (tracker row 22). That module
keeps the paper's coinductive `P_E(σ)` (`Phased.PhasedFrom`) separate from the
sequence reading (`Phased.PhasedSeq`), with `List` chains for finite executions
and `ℕ →` chains for infinite ones. Its correction is that the literal reading
admits `ω·2` pomsets without finite height. This PR instantiates it with the
TSO executions:

* `TsoPhasedFrom σ E` is `Phased.PhasedFrom Exec BState.upd σ E`.
* `TsoPhasedSeq σ E` is `Phased.PhasedSeq Exec BState.upd σ E`.
* `Phased.validPhase_exec_iff`: the finiteness requirement on a phase is
  automatic for `Exec`.
* `Phased.chain_exec_next`: in a chain, each phase starts at the previous final
  state, because `[σ|τ] = τ` for executions (`Exec.upd_snd`).

Still open (tracker row 22a):
* The proposition's items 1–4 (631837aa, #7826). The composition step that
  item 4 needs, `Exec(P₁) ; Exec(P₂) ⊆ Exec(P₁;P₂)`, is `Exec.seq` here.
* The termination-axiom claim for the TSO instance.

## Notes, corrections and disambiguations

* **Relational tests flush the buffer, so the paper's failing Dekker pomsets are
  not generated (checked structure, with one unchecked step).**
  * The paper prints only the integer binary clause
    `P_B_L(e₁ ⊙ e₂) = {(L;(P₁ ∥ P₂), v₁ ⊙ v₂, [ ]) | (Pᵢ, vᵢ, [ ]) ∈ P_T_[](eᵢ)}`
    and says the remaining clauses are analogous.
  * The test `y = 0` has the same syntactic form `e₁ ⊙ e₂`, and §3.3 (#7743)
    reads it with the same fork/join clause. Every test of a variable in the
    language is of this form.
  * `BExp.rel_pt_flush` checks the consequence: a test's TSO pomsets flush the
    whole buffer before reading, and end empty.
  * In the Dekker thread `x := 1; if y = 0 then z := 1 else skip`, the write
    `x := 1` is therefore global before the read of `y`, whether it was flushed
    after the assignment or by the test.
  * Hence the second and fourth families displayed in §3.3, where `y = v` is read
    before `x := 1` is flushed, are not TSO pomsets of the Dekker program. That
    step is argued here, not checked as a non-membership theorem.
  * `dekker_exec` is correct for the displayed pomset `dekker₂`. The program-level
    claim "Dekker fails under TSO" needs a test clause that reads under the
    buffer without flushing it. Choosing that clause is a semantic decision, not
    a proof step. Under the printed clauses, each Dekker thread makes its write
    global before it reads, as under SC; that Dekker then holds is expected but
    not proved here.
  * IRIW (whose reads are assignments, not tests) and Peterson (whose argument
    already assumes the write precedes the read) are unaffected.
* **Intended initial states are not vacuous (checked).** `petersonOk_exec` executes
  a Peterson-shaped pomset (both threads read `x = 2`) from `[x:0, x̄:v₀]`. The
  `x̄:v₀` disambiguation therefore does not make the Peterson claim hold
  vacuously.
* **IRIW and Peterson order contradictions (checked, per thread).**
  * `peterson_chain` covers the Peterson thread `x̄:=a → x:=a → x=b` under any
    environment whose foreign writes precede `x:=a`.
  * `iriw_reader` covers the IRIW reader `y=b → x=c` once `x:=a` precedes it.
  * `read_env` says what the reader's first read sees.

  The whole-pomset results only need F13a to split `⟦P⟧_Λ` into these thread
  chains.

* **Initial states must list buffer locations (checked).** Every action footprint
  `⟦x=v⟧`, `⟦x̄:=v⟧` and `⟦x:=v⟧` requires `x̄`. Environment steps never remove
  `x̄`. Hence every footstep of `⟦P⟧_Λ` has `x̄ ∈ dom σ'` for every location `x`
  that `P` touches (`FP.buf_isSome`). An execution of `P` therefore starts from a
  state with `σ(x̄) = v₀` at each such `x` (`Exec.buf_eq_zero`). The paper's
  initial states, such as "initialized to zero" and `⟨x:0, l:0, r:0⟩` for
  Peterson, must be read as including `x̄:v₀` for every location. Read literally,
  `⟨x:0, l:0, r:0⟩` admits no execution of any pomset that touches `x`, so the
  Peterson claim would hold vacuously. `dekker_exec` uses the intended reading,
  `allAt 0`.
* **`σ` need not have empty buffers.** Only `σ'` and `τ` are required to satisfy
  `ζ`. A state `σ ⊇ σ'` may hold non-empty buffer entries at locations that `P`
  does not touch, and they survive into `[σ|τ]`. `Exec.zeta` gives the
  empty-buffer case.
* **Displayed pomsets omit `δ`.** The TSO pomsets that `P_TSO` produces contain
  `δ` events, for example from evaluating a literal: `Example33.store_ptso`
  checks that `δ → x̄:=1 → x:=1 ∈ P_TSO(x := 1)`. The §3.3 Dekker families are
  displayed without `δ`. `dekker₂` is that displayed pomset. Relating it to
  `P_TSO(dekker)` goes through the `δ`-identification (`SkipEquiv`, row 14 of
  the tracker) and row X7.
* **Dekker execution (confirmed).** The paper's recipe works as stated: `Par`
  with `dekkerΛ = [x̄:=1, y=0, ȳ:=1, x=0, x:=1, z̄:=1, z:=1, y:=1, w̄:=1, w:=1]`,
  then `Seq` along each thread. The thread environments are
  `[x̄:=1, y=0, x:=1, z̄:=1, z:=1, y:=1, w:=1]` and
  `[ȳ:=1, x=0, x:=1, z:=1, y:=1, w̄:=1, w:=1]`.
* **§3.6, item 4 (textual).** The TeX (line 983) writes
  `{(σ₁,P₁,τ₂)};⋯;{(σₙ,Pₙ,τₙ)}`. The first triple should be `(σ₁,P₁,τ₁)`.
  Not checked in Lean.

[defs]: ../../Silmaril/Semantics/SparcTso/Execution/Defs.lean
[thms]: ../../Silmaril/Semantics/SparcTso/Execution/Thms.lean
