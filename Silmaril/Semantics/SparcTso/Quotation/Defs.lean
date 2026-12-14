module

public import Silmaril.Semantics.SparcTso.Fence.Defs
public meta import Lean.Elab.Macro

/-!
# Quotation for Kavanagh–Brookes §3.1 and §3.5

Open the scope `Silmaril.Semantics.SparcTso`. Identifiers denote Lean terms
of the location type. `val(t)` inserts a Lean value, `loc(t)` a location,
and `‹t›` an existing subtree. Operators in `bin`, `rel` and `conn` are
Lean functions. Braces delimit branches and loop bodies.
-/

namespace Silmaril.Semantics.SparcTso

public meta section

open Lean

declare_syntax_cat sparcExpr (behavior := symbol)
syntax:max ident : sparcExpr
syntax:max num : sparcExpr
syntax:max "-" num : sparcExpr
syntax:max &"true" : sparcExpr
syntax:max &"false" : sparcExpr
syntax:max &"val" "(" term ")" : sparcExpr
syntax:max &"loc" "(" term ")" : sparcExpr
syntax:max "‹" term "›" : sparcExpr
syntax:max "(" sparcExpr ")" : sparcExpr
syntax:70 sparcExpr:70 " * " sparcExpr:71 : sparcExpr
syntax:65 sparcExpr:65 " + " sparcExpr:66 : sparcExpr
syntax:50 sparcExpr:51 " = " sparcExpr:51 : sparcExpr
syntax:50 sparcExpr:51 " < " sparcExpr:51 : sparcExpr
syntax:40 "¬ " sparcExpr:40 : sparcExpr
syntax:35 sparcExpr:36 " ∧ " sparcExpr:35 : sparcExpr
syntax:30 sparcExpr:31 " ∨ " sparcExpr:30 : sparcExpr
syntax:max &"bin" "(" term ", " sparcExpr ", " sparcExpr ")" : sparcExpr
syntax:max &"rel" "(" term ", " sparcExpr ", " sparcExpr ")" : sparcExpr
syntax:max &"conn" "(" term ", " sparcExpr ", " sparcExpr ")" : sparcExpr

private partial def expandExpr (e : TSyntax `sparcExpr) : MacroM Term :=
  withRef e <| Macro.withIncRecDepth e do
    match e with
    | `(sparcExpr| ($a)) => expandExpr a
    | `(sparcExpr| ‹$t›) => pure t
    | `(sparcExpr| $n:num) => `(VExp.val $n)
    | `(sparcExpr| -$n:num) => `(VExp.val (-$n))
    | `(sparcExpr| true) => `(BExp.lit true)
    | `(sparcExpr| false) => `(BExp.lit false)
    | `(sparcExpr| val($t)) => `(VExp.val $t)
    | `(sparcExpr| loc($t)) => `(VExp.var $t)
    | `(sparcExpr| $x:ident) => `(VExp.var $x)
    | `(sparcExpr| $a + $b) => `(VExp.bin (· + ·) $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| $a * $b) => `(VExp.bin (· * ·) $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| $a = $b) =>
      `(BExp.rel (fun x y => decide (x = y)) $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| $a < $b) =>
      `(BExp.rel (fun x y => decide (x < y)) $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| ¬ $a) => `(BExp.not $(← expandExpr a))
    | `(sparcExpr| $a ∧ $b) => `(BExp.conn Bool.and $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| $a ∨ $b) => `(BExp.conn Bool.or $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| bin($f, $a, $b)) => `(VExp.bin $f $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| rel($f, $a, $b)) => `(BExp.rel $f $(← expandExpr a) $(← expandExpr b))
    | `(sparcExpr| conn($f, $a, $b)) => `(BExp.conn $f $(← expandExpr a) $(← expandExpr b))
    | _ => Macro.throwUnsupported

scoped macro "sparcv%[" e:sparcExpr "]" : term => do
  `(($(← expandExpr e) : VExp _ _))

scoped macro "sparcb%[" b:sparcExpr "]" : term => do
  `(($(← expandExpr b) : BExp _ _))

declare_syntax_cat sparcCmd (behavior := symbol)
syntax:max &"skip" : sparcCmd
syntax:max &"fence" : sparcCmd
syntax:max ident " := " sparcExpr : sparcCmd
syntax:max &"loc" "(" term ")" " := " sparcExpr : sparcCmd
syntax:max "‹" term "›" : sparcCmd
syntax:max "(" sparcCmd ")" : sparcCmd
syntax:20 sparcCmd:21 "; " sparcCmd:20 : sparcCmd
syntax:10 sparcCmd:11 " ∥ " sparcCmd:10 : sparcCmd
syntax:max "if " sparcExpr " then " "{" sparcCmd "}" " else " "{" sparcCmd "}" : sparcCmd
syntax:max "while " sparcExpr " do " "{" sparcCmd "}" : sparcCmd

-- The outer type ascription selects Cmd or FCmd throughout the tree.
private partial def expandCmd (c : TSyntax `sparcCmd) : MacroM Term :=
  withRef c <| Macro.withIncRecDepth c do
    match c with
    | `(sparcCmd| ($a)) => expandCmd a
    | `(sparcCmd| ‹$t›) => pure t
    | `(sparcCmd| skip) => `(.skip)
    | `(sparcCmd| fence) => `(FCmd.fence)
    | `(sparcCmd| $x:ident := $e) => `(.assign $x $(← expandExpr e))
    | `(sparcCmd| loc($x) := $e) => `(.assign $x $(← expandExpr e))
    | `(sparcCmd| $a; $b) => `(.seq $(← expandCmd a) $(← expandCmd b))
    | `(sparcCmd| $a ∥ $b) => `(.par $(← expandCmd a) $(← expandCmd b))
    | `(sparcCmd| if $b then { $a } else { $d }) =>
      `(.ite $(← expandExpr b) $(← expandCmd a) $(← expandCmd d))
    | `(sparcCmd| while $b do { $a }) => `(.whileDo $(← expandExpr b) $(← expandCmd a))
    | _ => Macro.throwUnsupported

scoped macro "sparc%[" c:sparcCmd "]" : term => do
  `(($(← expandCmd c) : Cmd _ _))

scoped macro "sparcf%[" c:sparcCmd "]" : term => do
  `(($(← expandCmd c) : FCmd _ _))

end

end Silmaril.Semantics.SparcTso
