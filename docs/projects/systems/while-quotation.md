# Quoting WHILE programs

Import the [quotation module][quote] and open the WHILE scope. The expected
type selects the target throughout the tree. With no target, `while%[...]`
builds a [sequential tree][syntax] over [String identifiers, UInt8 values
and no extra command leaves][expr]. `pwhile%[...]` changes the default to
the parallel tree. Both forms respect an explicit target.

```lean
import Silmaril.Semantics.While.Quotation.Defs

open Silmaril.Semantics.While

def count := while%[x := 0; while x < 3 do { x := x + 1 }]
def pair := pwhile%[x := 1 ∥ y := 2]

def copy {ι : Type} (dst src : ι) : Program ι UInt8 Empty :=
  while%[loc(dst) := loc(src)]

def signal : PProgram String UInt8 String :=
  while%[if ready = 1 then { atom(.extra "signal") ∥ x := 0 } else { skip }]
```

A bare `x` always uses its spelling, even when Lean has a local named `x`.
The default `Quote.Names String` yields `"x"`. To interpret spellings in
another alphabet, supply `Quote.Names ι` with a function `String → ι`.
Use `loc(t)` for a Lean term of type `ι` in a read or assignment destination.
It needs neither a name resolver nor decidable equality on identifiers.

| Form | Meaning in the generated syntax |
| --- | --- |
| `val(t)` | A literal whose value is the Lean term `t` |
| `‹t›` | A Lean value expression, guard or command subtree of the expected type |
| `atom(t)` | A leaf of the target's command alphabet |
| `bin(f, a, b)`, `rel(r, a, b)`, `conn(g, a, b)` | Binary value operation, comparison or Boolean connective supplied as a Lean function |

Multiplication binds more tightly than addition. Comparisons bind more
tightly than `¬`, followed by `∧` and then `∨`. Sequence binds more tightly
than `∥`. Both command operators associate to the right. Use parentheses to
change grouping and braces around both branches and each loop body.

## Custom targets

`Quote.While C A G` builds skip, leaves, sequences, conditionals and loops.
For example, `while%[while ‹g› do { atom(a) }]` needs only this instance,
a guard `g : G` and a leaf `a : A`. `Quote.ParallelWhile` extends it with
parallel composition. A sequential target rejects `∥` even inside a branch
or loop. `Quote.Assignment`, `Quote.Value`, `Quote.Guard` and `Quote.Fence`
are separate syntax capabilities. See the [custom carrier and renaming
tests][tests] for examples.

## Migrating SPARC quotation

Import the [SPARC adapter][adapter] and open the WHILE scope. Annotate the
target as `SparcTso.Cmd ι V` or `SparcTso.FCmd ι V`. Replace legacy Lean
names with `loc(t)` on both sides of assignments and in guards.

```lean
import Silmaril.Semantics.SparcTso.Quotation.Defs

open Silmaril.Semantics.SparcTso
open scoped Silmaril.Semantics.While

example {ι : Type} (x : ι) :
    (while%[loc(x) := loc(x) + loc(x); fence] : FCmd ι UInt8) =
    sparcf%[x := x + x; fence] := rfl
```

The four legacy quotes (`sparc%`, `sparcf%`, `sparcv%`, `sparcb%`) retain
Lean-name lookup and direct constructor expansion, including patterns. They
share the grammar and recursive expander with WHILE. The [migration
tests][migration] compare trees within the same SPARC target. Both reads
in `x + x` survive, as do both operands of an eager Boolean connective.

The [SPARC source guide][guide] distinguishes wrapping bytes from the
paper's unbounded integers. Use `Int` for the latter and function hooks for
other binary operators. Only the fenced SPARC target supplies `fence`.
The paper gives no program-order rule for it. A finite loop tree can denote
infinite behavior. Quotation makes no claim of execution adequacy or
equivalence between [observation models][models].

### Deprecation plan

1. Use `while%` for new SPARC command terms. The [loop observations][loops]
   and [PwT decoder examples][decoder] use this form. When a projection
   such as `.exec` needs the command type first, annotate the quote.
   Keep the legacy heads available without warnings during migration.
2. Migrate remaining command terms with explicit `loc(t)` for Lean names.
   Check their constructor trees and rerun the original proofs. The
   [quotation tests][migration] also check that applying [`toCmd`][convert]
   to a default `pwhile%` tree yields the same unfenced byte command as
   quoting directly into SPARC.
3. Keep direct constructor patterns and standalone value and guard quotes
   supported. The WHILE entry points currently elaborate command terms.
   For example, a legacy skip pattern can be written `.skip`, but changing
   only the quote prefix does not preserve pattern matching or Lean-name
   lookup. Supply and test replacements for these uses before deprecating
   their heads.
4. Recheck all callers, including documentation and compatibility tests,
   before retiring any head. Remove it only after its callers have migrated
   or have an explicit replacement. Keep the shared grammar.

## Check the examples

```sh
lake --wfail build +Silmaril.Semantics.While.Quotation.Tests +Silmaril.Semantics.SparcTso.Quotation.Tests
lake env leanchecker --fresh Silmaril.Semantics.While.Quotation.Tests
lake env leanchecker --fresh Silmaril.Semantics.SparcTso.Quotation.Tests
```

[quote]: ../../../Silmaril/Semantics/While/Quotation/Defs.lean
[syntax]: ../../../Silmaril/Semantics/While/Syntax/Defs.lean
[expr]: ../../../Silmaril/Semantics/While/Expressions/Defs.lean
[tests]: ../../../Silmaril/Semantics/While/Quotation/Tests.lean
[adapter]: ../../../Silmaril/Semantics/SparcTso/Quotation/Defs.lean
[migration]: ../../../Silmaril/Semantics/SparcTso/Quotation/Tests.lean
[guide]: sparc-tso-while.md
[models]: ../logic/pwt-sparc-assignments.md
[loops]: ../../../Silmaril/Semantics/SparcTso/Observation/Tests.lean
[decoder]: ../../../Silmaril/Proofs/Logic/PwTInstitution/Sparc/Examples.lean
[convert]: ../../../Silmaril/Semantics/While/SparcTso/Syntax/Defs.lean
