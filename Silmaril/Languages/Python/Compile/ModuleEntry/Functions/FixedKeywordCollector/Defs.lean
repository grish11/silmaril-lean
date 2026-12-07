module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordCollector.Defs

/-! # Checked module definitions and explicit calls for fixed keyword collectors -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector

open Source (ArgumentKind Parameter Scope ScopeTree Stmt)
open Compile.Closure (frameLayout)
open Core.Closure (ParameterSlot Parameters Slot)
open Core.Closure.Call.FixedKeywordCollector (Signature)
open Core.Module.Dictionary (Argument Entry)

structure Definition where
  child : ScopeTree
  signature : Signature
  parameters : Parameters (frameLayout child.scope)
  members : List (Slot (frameLayout child.scope))

/-- Require sole trailing `**`, an immutable integer default suffix, and a
return display of exactly the declared local parameters in order. -/
def definition? (child : ScopeTree) (name : String) (declaration : List Parameter)
    (body : List Stmt) : Option Definition := do
  let collector ← declaration.getLast?
  let .varKeyword := collector.kind | none
  let fixed := declaration.dropLast
  let names := declaration.map (·.name)
  let [.return_ (some (.tuple items))] := body | none
  let returned ← items.mapM fun | .name member => some member | _ => none
  unless !fixed.isEmpty && fixed.length ≤ 4 && fixed.all Compile.Closure.Body.savedIntFormal &&
      collector.defaultValue.isNone && collector.annotation.isNone &&
      returned == names && child.scope.context.parameters == names do none
  let saved ← Compile.Closure.Body.savedIntValues? fixed
  let defaults ← saved.mapM fun | .int value => some value | _ => none
  let slots ← names.mapM fun parameter => do
    let some ⟨.local slot, _⟩ := (Compile.Closure.Body.lowerSlot child.scope parameter).toOption | none
    return (ParameterSlot.local slot : ParameterSlot (frameLayout child.scope))
  if unique : slots.Nodup then
    return ⟨child, ⟨name, fixed.map (·.name), defaults⟩, ⟨slots, unique⟩, slots.map ParameterSlot.slot⟩
  else none

structure CallSite where
  destination : String
  callee : String
  inputs : List (Option String × Argument)

/-- Explicit operands only. In particular a dictionary display in a `**`
operand is not treated as a list of explicit keyword arguments. -/
def call? (scope : Scope) (collectors : List String) (statement : Stmt) : Option CallSite := do
  let some ⟨(destination, expr), _⟩ := Compile.Closure.Body.assignment? statement | none
  let some (.name callee, arguments) := KeywordCollector.call? expr | none
  unless collectors.contains callee && arguments.length ≤ 8 do none
  let _ ← globalReference? scope callee
  let _ ← globalReference? scope destination
  let inputs ← arguments.mapM fun
    | (.positional, value) => (Dictionary.argument? scope value).map (none, ·)
    | (.keyword name, value) => (Dictionary.argument? scope value).map (some name, ·)
    | _ => none
  unless decide ((inputs.filterMap Prod.fst).Nodup) do none
  return ⟨destination, callee, inputs⟩

inductive Expected where
  | atom (value : Core.Module.Dictionary.Atom)
  | dictionary (display : List Entry)

structure Indexed where
  callee : String
  receiver : String
  index : Int
  expected : Expected

/-- Check the syntax and defer the receiver and helper to live lookup. -/
def indexed? (scope : Scope) (tuples : List String) (statement : Stmt) : Option Indexed := do
  let .expression expr := statement | none
  let some (.name callee, [(.positional, .subscript (.name receiver) (.integer index)),
    (.positional, expected)]) := KeywordCollector.call? expr | none
  unless tuples.contains receiver do none
  let _ ← globalReference? scope callee
  let _ ← globalReference? scope receiver
  let rhs ← match expected with
    | .dictionary display => (display.mapM Dictionary.entry?).map Expected.dictionary
    | source => (Dictionary.atom? source).map Expected.atom
  return ⟨callee, receiver, index, rhs⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector
