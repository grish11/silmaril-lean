# Forth programs and institutions

[Programs and models](Defs.lean) · [Institution laws](Thms.lean) ·
[Concrete language comparisons](Languages/Thms.lean) · [Examples](Languages/Examples.lean)

Use `Silmaril.Calculi.Forth.Institution` for the untyped language.
The category `Programs X` has one object, the stack interface. Its arrows
are actual lists of Forth words. Composition runs the left list first.
Empty code is the identity. The category has syntactic equality, so a
compiler can distinguish different programs with the same behavior.
`interpret` builds a functor from proofs for empty code and append.
`categories` acts on alphabet maps by the renaming functor `rename`.

## Signatures, models and observations

An [alphabet](../Maps/Defs.lean) distinguishes cells, dictionary names and
primitive opcodes. Its maps may identify symbols and translate literals.
A model has a concrete target and a map `names` from the public alphabet
into that target. The target can use additional names and primitives in
recursive dictionary entries. Reduct precomposes `names` and leaves the
entire target intact. In particular, it never needs to invert an opcode
map or reconstruct a dictionary in a smaller alphabet.

For a family of targets `sig : T → Alphabet`, supply an `Observation sig`
to obtain `B.institution`. Each model category is discrete. An equation
compares behavior sets for equality. A refinement `le f g` requires every
observation of `f` to occur for `g`. `Model.satisfaction` is the equivalence
between translating a sentence and reducing the model. The corresponding
functor law is `Model.semantics_reduct`. An arbitrary observation need
not respect concatenation. Check this separately before using observed
equality to quotient programs.

## Concrete dialects

`legacyInstitution` records each input stack together with the finite
outcome of [Forth.Eval](../Defs.lean), starting without return frames.
Success retains the whole stack, with its top at the head. Error retains
the fault tag. This interpreter has no external world. An infinite execution
contributes no pair. Step counts are invisible.

* `mem_lower_iff` characterizes the decoded behavior of a raw language by
  all finite budgets of its interpreter.
* `hide` compiles explicit primitives and branches to calls in the
  [named language](../Languages/Thms.lean). `hide_natural` commutes with
  renaming. `Model.sat_hidden_iff` transports equations and refinements,
  including those involving recursive definitions or faults.
* `Model.sat_retarget_iff` changes the concrete presentation along a strict
  map with a bijection on cells. Surjectivity covers all target inputs.
  Injectivity reflects equality and inclusion of outcomes. The name and
  opcode maps have neither restriction.
* `Model.sat_map_iff` works for other target languages too. Supply a code
  translation, an injective encoding of observations, and a proof that
  the target behavior of compiled code is exactly the encoded source set.

The examples interpret two public opcodes as the same stack operation.
They prove a copy equation on every input and transport it to dictionary
calls. Copy followed by pop fails to refine the empty program because
copy faults on the empty stack.

## Check

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.Forth.Institution.Languages.Examples
lake env leanchecker --fresh Silmaril.Calculi.Forth.Institution.Languages.Examples
```
