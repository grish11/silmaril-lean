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
(rows 20 and 22 point here). Footprints are on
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
| X2 | Basic laws of executions; well-defined up to isomorphism | `Lin.gamma`, `Lin.finite`, `Lin.iso`, `Exec.iso`, `lin_of_pairwise`, `Exec.finite_events`, `Exec.finite`, `Exec.zeta`, `Exec.upd_snd`, `FP.buf_isSome`, `Exec.buf_eq_zero` | done |
| X3 | Dekker fails under TSO: the second Dekker TSO pomset of §3.3 is executable from `x = y = 0` (with `Λ` such that `y=0 < y:=1`, `x=0 < x:=1`, by `Par` then `Seq`) | `ExecutionExamples.dekker₂`, `dekkerΛ`, `allAt`, `dekker_lin`, `dekker_fp`, `dekker_exec`, `dekker_executable`, `dekker_final` | done (pomset level) |
| X4 | IRIW: the pomset `x̄:=1→x:=1 ∥ ȳ:=1→y:=1 ∥ x=1→y=0 ∥ y=1→x=0` is not executable | — | blocked: F13a |
| X5 | Peterson: `x̄:=1→x:=1→x=2 ∥ x̄:=2→x:=2→x=1` is not executable | — | blocked: F13a |
| X6 | Peterson reduction: `x̄:=v → x=v' → x:=v` in a command's TSO pomset forces `v = v'` | — | open (§3.3 only) |
| X7 | Program-level statements: `Exec(dekker) ∋ (σ₀, σ)` with `z = w = 1`; IRIW and Peterson for the programs | — | open: `δ` handling, `P_TSO` membership; Peterson also X5, X6 |
| X8 | §3.6 execution pomsets `P_E(σ)`, `π₂`, phased executions `P_E(P)`, termination axiom, the four-part proposition | — | open (plan below) |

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

  With these, the paper's arguments reduce to finite footstep computations:
  * IRIW: the reader `y=1 → x=0` under `Λ₄` with `x:=1 <_{Λ₄} y:=1`.
  * Peterson: `{([x:0],[x:2])} ◁ ⟦x=1⟧ = ∅`.

  `Footprint.Thms` already provides `seqFp_read_buffered`, `mem_envFp_iff` and
  Prop. 3.9 for those computations.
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
proved as the internal construction helper `Execution.chain_mem` (in
`Proofs/…/Execution/Chain.lean`), which is not exported from the header. It
should be replaced by the footprint development's Cor. 3.7 once that lands.

### Plan for §3.6 (row X8)

The paper defines `P_E(σ)` coinductively, as pomsets of triples
`(σ, P, τ)` with `(σ, τ) ∈ Exec(P)`. Unfolding the two clauses, these are exactly
the linear pomsets of finitely many or ω many phases in which each phase starts
from the update of the previous one. The planned module
`Silmaril.Semantics.SparcTso.Execution.Phased` keeps this separate from `Exec`:

* A phase is a triple `(σ, P, τ)` with `(σ, τ) ∈ Exec(P)`.
* A finite phased execution is a non-empty `List` of phases with
  `σᵢ₊₁ = [σᵢ|τᵢ]`. By `Exec.upd_snd`, `[σᵢ|τᵢ] = τᵢ`.
* An infinite phased execution is a sequence `ℕ → phase` with the same chaining.
  It is not a `List`.
* `π₂` is the finite `Pomset.seq` composition of the phases, or `Pomset.omegaSeq`
  for an infinite execution. A phased execution of `P` satisfies `π₂(E) ≅ P`
  (`Pomset.Iso`).
* The coinductive `P_E(σ)` is proved equal to the union of the two cases. This
  shows that the explicit representation is not a replacement of the paper's
  infinite notion.
* The proposition's items 1 and 2 (finite `P` iff finite `E`) and the
  termination-axiom claim follow from `FiniteHeight`/finiteness of `omegaSeq`.
* Items 3 and 4 need `Exec(P₁) ; Exec(P₂) ⊆ Exec(P₁;P₂)`. That inclusion needs
  `Lin` of a concatenation and, for `Pomset.seq` carriers, `Exec.iso`.

## Notes, corrections and disambiguations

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
