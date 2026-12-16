# Flowchart completeness in Neel Krishnaswami’s SSA calculus

**Neel Krishnaswami** wrote *ssa-v2*, the machine semantics and proof
rules used here, and posed C3 in `notes/lab-assertions.md` §6.4.
See also `notes/lab-assertions-ideas.md` §§6.2 and 6.7 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [pinned port](../../../docs/projects/ssa-krishnaswami.md).
The results below are **new Silmaril proofs**. The original calculus is unchanged.

## Which version of C3?

C3 asks whether the control and fix rules suffice for equations of
unit-action flowcharts valid under all interpretations of the actions.
[Language.C3At](../AssertionCompleteness/Targets/Defs.lean) specifies
the model class, common assertions, inputs and exits.
Validity means the pinned `SSA.Ref.EqReg`. Both sides must be safe
and have the same machine outcomes in every frame. Divergence counts
as an outcome. The machine does not report an action trace.

[ControlEq](../AssertionCompleteness/Targets/Rules.lean) selects structural
and congruence rules, value rewrite, beta/eta and **all five** fix rules
from `SSA.Ref.Der`. Equational premises also need this certificate.
Typing premises may use the full calculus. The certificate concerns
existence of a proof by those rules, independently of the identity of a
proof in `Prop`.

**C3 fails if validity ranges over all interpretations of a given framed
instruction specification.** The example needs no data, tests or loops.
There is no claim that its equation is valid when the specification
itself varies. In particular C3 for freely varying state-changing
actions and tests remains open.

## Why the rules cannot prove the equation

[UnitAction](UnitAction/Defs.lean) compares `tick(); exit()` and
`exit()`, with empty inputs and unrestricted assertions. The only
action used has type unit to unit and the specification
`{emp} tick() {emp}`. The additional scheduler symbol required by
`Ref.Model` occurs in neither program. `World` ranges over all models
meeting the port’s soundness hypotheses for these specifications.
It contains [heaps](UnitAction/Model.lean), with the standard heap,
name space and scheduler behavior. There are no region axioms.

* `World.tick_step` derives the singleton, state-preserving step
  from `Ref.Spec.Valid`. Take empty ownership and the entire state as
  frame. Any private names outside the support disappear under the
  port’s `Nom.Res` equality.
* [control_preserves_return](Thms.lean) holds in **any** model meeting
  the hypotheses of `Ref.Der.sound`. On admissible inputs the two
  trees agree on every return before the first action node.
  [Iteration](../../Proofs/SSA/AssertionFlowcharts/Iteration.lean)
  reduces this observation of least iteration to a finite path.
  [RulesFix](../../Proofs/SSA/AssertionFlowcharts/RulesFix.lean)
  uses the variant in `fixUnique` and matches paths through an arbitrary
  mediator in `fixSim`. Typed silent edges preserve the owned state.
  The proof permits arbitrary intermediate terms.
* [tick_valid, tick_not_control, not_C3At and not_C3](UnitAction/Thms.lean)
  combine these facts. Only the direct exit returns silently. No choice
  of effect algebra gives a control proof, even in a single member of
  the class. With the example’s effects both programs have total typings.

## A repair using an existing rule

Add the pinned `Der.discard` of §4.10. [WithDiscard](Defs.lean) allows
chains of control equations and discard instances. In particular every
`Repaired` equation has a `Ref.Der` witness.

[normalize and complete](Thms.lean) apply to arbitrary control graphs
with one exit. Each region needs a **total, read-only typing** whose
postcondition implies that the returned value equals a given pure
expression. For unit, `returns_unit` removes the value condition.
The identity effect must carry all three predicates.
The proof rewires the exit to return the pure expression, discards
the region, and uses conditional value rewrite on the resulting jumps.
For the unrestricted exit contract, derivability by these chains is
equivalent to framed validity. `tick_discard` supplies the concrete
derivation missing from C3. This repair needs no new rule of inference
or hypothesis equating the programs. It does not normalize blocking,
diverging or state-changing regions.

## Checking and source map

```sh
lake build --wfail +Silmaril.SSA.AssertionFlowcharts.Checks
```

[Examples](Checks.lean) import the generic and unit-action results.
Open `Silmaril.SSA.AssertionFlowcharts`. The port keeps the original
`SSA` namespace. In the pinned source the relevant files are
`lean/SSA/Lab/Syntax.lean`, `lean/SSA/Tree/Dagger.lean`,
`lean/SSA/Run/Defs.lean` and
`lean/SSA/Ref/{Model,Term,Judge,Sound,Effect}.lean`.
Krishnaswami discusses iteration theories and guarded Kleene algebra
with tests in the cited §6.7. The proofs here require no completeness
theorem for either theory.
