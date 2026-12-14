# Renaming WHILE expressions and programs

[Expressions.Defs](../../Silmaril/Semantics/While/Expressions/Defs.lean)
specializes the [WHILE grammars](../../Silmaril/Semantics/While/Syntax/Defs.lean)
in the namespace `Silmaril.Semantics.While`. Use `Program String UInt8 Empty`
for sequential byte programs with string identifiers and only assignment
leaves. `PProgram` allows parallel composition anywhere in the tree.

| Type | Constructors | Renaming |
| --- | --- | --- |
| `VExpr ι V` | `.val`, `.var`, `.bin` | `VExpr.map f` |
| `BExpr ι V` | `.lit`, `.rel`, `.not`, `.conn` | `BExpr.map f` |
| `Atom ι V X` | `.assign`, `.extra` | `Atom.map f h` |

The identifier map `f` acts on assignment targets and variable leaves.
The caller supplies `h` for extension leaves. For an extension family
`X ι`, this can be the family's own map from `X ι` to `X ι'` along `f`.
Binary nodes keep their Lean functions, operands in order and bracketing.
Operator spellings are not recorded. A frontend that needs distinct operator
symbols or different arities can supply its own alphabets to `Syntax.Cmd`
and `Syntax.PCmd`.

[Expressions.Thms](../../Silmaril/Semantics/While/Expressions/Thms.lean)
proves `map_id`, `map_comp` and `map_injective` for each row. Identity and
composition hold for arbitrary maps. Injectivity follows from injectivity of
`f` and, for atoms, of `h`. The [command laws](../../Silmaril/Semantics/While/Syntax/Thms.lean)
lift these results to programs. For example, let each extension leaf carry
one identifier, so both maps are `f`.

```lean
import Silmaril.Semantics.While.Expressions.Thms
import Silmaril.Semantics.While.Syntax.Thms

open Silmaril.Semantics.While

example {ι κ : Type} (f : ι → κ) (hf : Function.Injective f) :
    Function.Injective
      (Syntax.Cmd.map (Atom.map f f) (BExpr.map f) :
        Program ι UInt8 ι → Program κ UInt8 κ) :=
  Syntax.Cmd.map_injective (Atom.map_injective hf hf) (BExpr.map_injective hf)

example {ι κ : Type} (f : ι → κ) (x y : ι) (op : UInt8 → UInt8 → UInt8) :
    Syntax.PCmd.map (Atom.map f f) (BExpr.map f)
      (.par (.atom (.assign x (.bin op (.var y) (.val 7)))) (.atom (.extra y)) :
        PProgram ι UInt8 ι) =
      .par (.atom (.assign (f x) (.bin op (.var (f y)) (.val 7)))) (.atom (.extra (f y))) :=
  rfl
```

These laws concern finite syntax, including finite loop bodies. They specify
no execution length, evaluation order, atomicity or observations. Adequacy
for finite or infinite executions requires a separate argument in each model.
The [SPARC and PwT comparison](logic/pwt-sparc-assignments.md) describes why
even matching assignment syntax does not establish backend equivalence.

## Checking

The expressions import only the shared grammar and Lean core. From the
repository root with the pinned toolchain, run

```sh
lake build --wfail +Silmaril.Semantics.While.Expressions.Thms +Silmaril.Semantics.While.Syntax.Thms
lake env leanchecker --fresh Silmaril.Semantics.While.Expressions.Thms
```
