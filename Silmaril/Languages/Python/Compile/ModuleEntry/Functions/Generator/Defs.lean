module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs

/-! # Checked module generator-function profile

Simple positional formals, uncaptured local slots, a straight-line suite
with flat range loops and integer-guarded while loops, and `yield` statements
or assignments to one lexical local. Captured cells are not lowered to private locals.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Generator

open Silmaril.Languages.Python.Source
open Silmaril.Languages.Python.Compile.Closure (frameLayout)

abbrev Program := Core.Closure.Generator.Definition
abbrev Step := Core.Closure.Generator.Step
abbrev Read := Core.Closure.Generator.Read
abbrev Clause := Core.Closure.Generator.Clause

def localSlot (scope : Scope) (name : Name) : Option Nat := do
  let .local index ← (Compile.Closure.Body.lowerSlot scope name).toOption.map Subtype.val | none
  return index.val

def read (scope : Scope) : Expr → Option Read
  | .integer value => some (.literal (.int value))
  | .none_ => some (.literal .none)
  | .text points => (Core.Text.ofPoints? points).map (fun text => .literal (.text text))
  | .name name => (localSlot scope name).map .local
  | _ => none

def append (scope : Scope) (receiver : Name) (rhs : Expr) : Option Step :=
  return .append (← localSlot scope receiver) (← read scope rhs)

def globalName (scope : Scope) (name : Name) : Bool :=
  scope.access name == some .implicitGlobal || scope.access name == some .declaredGlobal

def positionals (arguments : List (ArgumentKind × Expr)) : Option (List Expr) :=
  arguments.mapM fun | (.positional, expression) => some expression | _ => none

def callAssign (scope : Scope) (target : Nat) (name : Name) (arguments : List Expr) : Option Step := do
  unless globalName scope name && !arguments.isEmpty do none
  return .callAssign target name (← arguments.mapM (read scope))

def assign (scope : Scope) (name : Name) (rhs : Expr) : Option Step := do
  let target ← localSlot scope name
  match rhs with
  | .list_ [] => return .emptyList target
  | .yield_ value => return .yieldAssign target (← read scope (value.getD .none_))
  | .call (.name name) arguments => callAssign scope target name arguments
  | .callWith (.name name) arguments => callAssign scope target name (← positionals arguments)
  | expression => return .assign target (← read scope expression)

def step (scope : Scope) : Stmt → Option Step
  | .assign name value | .assignTargets [.name name] value => assign scope name value
  | .augAssign name .add value => return .add (← localSlot scope name) (← read scope value)
  | .expression (.yield_ value) => (read scope (value.getD .none_)).map .yieldValue
  | .expression (.call (.name "___assertEqual") [left, right])
  | .expression (.callWith (.name "___assertEqual") [(.positional, left), (.positional, right)]) => do
    unless globalName scope "___assertEqual" do none
    return .assertEqual "___assertEqual" (← read scope left) (← read scope right)
  | .expression (.call (.attribute (.name receiver) "append") [argument])
  | .expression (.callWith (.attribute (.name receiver) "append") [(.positional, argument)]) => append scope receiver argument
  | _ => none

def rangeOperands : Expr → Option (List Expr)
  | .call (.name "range") arguments => some arguments
  | .callWith (.name "range") arguments => positionals arguments
  | _ => none

def clause (scope : Scope) : Stmt → Option Clause
  | .for_ (.name name) source body [] => do
    unless globalName scope "range" do none
    let operands ← rangeOperands source
    if operands.isEmpty || operands.length > 3 then none else
      return .eachRange (← localSlot scope name) (← operands.mapM (read scope)) (← body.mapM (step scope))
  | .while_ (.comparison left [(.lt, right)]) body [] =>
    return .whileLess (← read scope left) (← read scope right) (← body.mapM (step scope))
  | statement => (step scope statement).map .step

def check (scope : Scope) (name : Name) (parameters : List Parameter) (body : List Stmt) : Option Program := do
  unless scope.context.containsYield && scope.cells.isEmpty && scope.captures.isEmpty &&
      parameters.all Compile.Closure.Body.fixed do none
  let positional ← parameters.mapM fun formal => localSlot scope formal.name
  let code ← body.mapM (clause scope)
  return ⟨name, (frameLayout scope).locals, positional, code⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Generator
