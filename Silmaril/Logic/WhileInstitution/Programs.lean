module

public import Silmaril.Logic.WhileInstitution.Programs.Thms

/-! # Comparing sequential and parallel WHILE programs

`seqInst A G O` and `parInst A G O` compare observation sets for programs
over the leaf alphabet `A` and guard alphabet `G`. In `.le impl spec`, the
implementation's observations must be a subset of the specification's.

For fixed alphabets `X` and `Y`, take the constant functors
`(Functor.const (Silmaril.Inst.Disc Unit)).obj X` and similarly for `Y`.
Alternatively, `holds_fold_toPar` works directly on a single pair of alphabets.

Program trees are finite. The model determines which executions are observed,
including whether infinite executions contribute observations. Consequence
reflection supplies no adequacy theorem for a chosen execution model.
-/
