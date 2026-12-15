# Query a deep PwT command

Import [Deep.Thms](../../../Silmaril/Logic/PwTInstitution/Deep/Thms.lean).
In `Silmaril.Logic.PwTInstitution`, `Deep.commandInstitution` takes
[frontend commands](../systems/pwt-frontend.md) as sentences. The thread
and optional completeness filter work as in the
[statement institution](pwt-institution.md). For example, open
`Silmaril.Semantics.PwT.Frontend` and its scoped notation to write

```lean
Deep.ofCommand α (r :=ₚ Term.ifEq (.var r) (.byte 0) (.byte 7) (.byte 3)) false
```

This assigns a **register**. Use `.store ⟨x⟩ .relaxed rhs` for memory.
`Deep.ofCommand_iff` unfolds satisfaction at the canonical binding to
existence of a frontend result in the chosen candidate set. A restricted
signature also needs a decidable scope proof, including destinations and
both arms of every selection. The [checked example](../../../Silmaril/Proofs/Logic/PwTInstitution/Deep/Examples.lean)
moves the register to a different number and pulls the singleton result
query back along that map.

## What commutes

* `Deep.lower_rename` gives literal formula equality for pure term
  lowering when the two atom contexts commute. `Deep.test_rename`
  specializes it to guards. This is formula compilation. Arbitrary
  selection trees need no encoding as atomic Coq expressions.
* `Deep.translate_embed` commutes with inclusion of all eight statement
  constructors. `Deep.results_embed` identifies their exact admitted
  results at **every** binding. `Deep.coqToCommand` packages the
  inclusion as an institution comorphism.
* `Deep.results_translate` and `Deep.satisfaction` apply to **all**
  commands. Reduct precomposes the binding. Both paths produce the same
  physical command, leaving event names, worlds, candidates, transformer
  indices and termination untouched. The fallback outside the vocabulary
  can collide with an image. Only scoped occurrences enter the
  composition proof.

The semantics uses the fixed-location Coq rules and the frontend's pure
term extension. The separate draft semantics is outside this construction.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.PwTInstitution.Deep.Thms +Silmaril.Proofs.Logic.PwTInstitution.Deep.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.PwTInstitution.Deep.Examples
```
