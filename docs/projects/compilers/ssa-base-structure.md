# Structural rules for Neel Krishnaswami’s λ_lab with assertions

Neel Krishnaswami wrote *ssa-v2*, including “λ_lab with assertions: the theory”
(`notes/lab-assertions-theory.md`), the base judgment and the concurrent proofs.
See the [attribution and source pin](../../../NOTICES/KrishnaswamiSSA/README.md).
This extension supplies new base proofs, adapting his rule induction and
assertion lemmas from `lean/SSA/Conc/Meta*.lean`. It leaves the original
judgments and their soundness theorems unchanged.

Import [`Silmaril.SSA.BaseStructure.Thms`](../../../Silmaril/SSA/BaseStructure/Thms.lean).
Names below are in `SSA.BaseStructure`. Run
`lake build --wfail +Silmaril.SSA.BaseStructure.Thms` and
`lake env leanchecker --fresh Silmaril.SSA.BaseStructure.Thms`.

## Which rules occur in a derivation?

`Rule`, `On` and `Step` are generated from the 123 constructors of
`SSA.Ref.Der` by Krishnaswami’s `Conc.MetaRules`. `On Sg E R j` requires
membership in `R` at every inference. `Step` exposes one inference with a
supplied predicate on its premises. `toOn`, `toDer`, `mono` and `stepOn`
connect these presentations to the pinned judgment. No model soundness or
axiom validity premise is needed for the transformations.

## Sequencing effects (§6.6, S13)

`der_iff_noThen` eliminates both `thenReg` and `thenLab` from all four
judgments. `thenOK` also yields any algebraic suffix on a typing. The
restricted `noThen` adds only region sub-effect and, when equality can change
a typing effect, the rules changing label effects in equations.

`ThenLaws` states the weakening, predicate, order and sequencing laws used
by the proof. Reassociation under a second prefix uses right monotonicity
for parallel composition and the two compound total ghost rules. Unlike the
concurrent rule, base `thenLab` accepts any `Fx`. `Represents` supplies a
preimage at each context when this rule is permitted. We do not deduce
surjectivity or these laws from the weaker soundness interface `Ref.EffAlg`.
`heap_represents` and `heap_then` discharge them for `HeapTypicality.effects`.

## Separating frames (§1.5, S5)

`frameOK` constructs a derivation beside an arbitrary frame without using
`frameReg`, `frameLab`, `frameEq` or `frameEqLab`. This uses only
`FrameLaw`, the frame clause of (F6) for the precondition-indexed order.
`noFrame` specializes to the empty frame and adds no rules. The parallel
threads and the premise with a unique heap in `replace` retain their
original types. In `ax` the two frames combine. In `fixSim` framing commutes
with setting the label effects. `der_iff_noFrame` and
`der_iff_noThen_noFrame` give the unrestricted equivalences.
`heap_frame` proves the order property for the standard heap.

## Value contexts (§§1.3–1.4, S2–S3)

`EffectSubst.map` sends each effect over Γ to one over the target context.
Its laws include identity, composition, binder lifting, invariance of
`fx`, the action generators, sequencing, join, and transport of the
precondition-indexed sub-effect relation. `heapSubst` instantiates the
interface. `subst` acts on the actual terms, assertions, label types
and the region effect. Logical parameters represented by pure values
occurring only in assertions are included.

`der_single` substitutes for the newest variable in **all 123 rules**.
`on_subst` and `der_subst` give simultaneous substitution.
Freshness after substitution implies freshness for the old environment,
which suffices at `new`, `opFresh`, `congNew` and `newInhaleTotal` by
consequence. The total premise of `replace` instead promises freshness
at an exit. `Admissible` therefore requires equality of environment
supports when `replace` is enabled. `admissible_single` and
`admissible_lift` prove this condition for value elimination and its
lifts. The axiom schema absorbs substitution by composition.

`on_wk` adds any variable when the derivation omits `replace`.
The rule set must contain consequence and allow its equational form
when it allows `congNew`. This proof does not establish arbitrary
support-increasing weakening through `replace` or refute it.
