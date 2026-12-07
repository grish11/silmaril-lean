module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordCollector.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread.Defs

/-! # Checked module definitions and explicit calls for fixed keyword collectors -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector

open Source (ArgumentKind Parameter Scope ScopeTree Stmt)
open Compile.Closure (frameLayout)
open Core.Closure (ParameterSlot Parameters Slot)
open Core.Closure.Call.FixedKeywordCollector (Signature)
open Core.Closure.Call.KeywordSpread (Inputs Group Mapping)
open Core.Module.Dictionary (Argument Entry)

structure Definition where
  child : ScopeTree
  signature : Signature
  parameters : Parameters (frameLayout child.scope)
  members : List (Slot (frameLayout child.scope))

/-- Require trailing `**`, an optional preceding `*args`, an immutable integer
fixed default suffix, and a return display of the declared locals in order. -/
def definition? (child : ScopeTree) (name : String) (declaration : List Parameter)
    (body : List Stmt) : Option Definition := do
  let collector ← declaration.getLast?
  let .varKeyword := collector.kind | none
  let leading := declaration.dropLast
  let rest := leading.getLast?.filter fun parameter => match parameter.kind with
    | .varPositional => true
    | _ => false
  let fixed := if rest.isSome then leading.dropLast else leading
  let names := declaration.map (·.name)
  let [.return_ (some (.tuple items))] := body | none
  let returned ← items.mapM fun | .name member => some member | _ => none
  unless !fixed.isEmpty && fixed.length ≤ 4 && fixed.all Compile.Closure.Body.savedIntFormal &&
      rest.all (fun parameter => parameter.defaultValue.isNone && parameter.annotation.isNone) &&
      collector.defaultValue.isNone && collector.annotation.isNone &&
      returned == names && child.scope.context.parameters == names do none
  let saved ← Compile.Closure.Body.savedIntValues? fixed
  let defaults ← saved.mapM fun | .int value => some value | _ => none
  let slots ← names.mapM fun parameter => do
    let some ⟨.local slot, _⟩ := (Compile.Closure.Body.lowerSlot child.scope parameter).toOption | none
    return (ParameterSlot.local slot : ParameterSlot (frameLayout child.scope))
  if unique : slots.Nodup then
    return ⟨child, ⟨name, fixed.map (·.name), defaults, rest.isSome, [], true⟩, ⟨slots, unique⟩, slots.map ParameterSlot.slot⟩
  else none

structure CallSite where
  destination : String
  callee : String
  inputs : Inputs

def mapping? (scope : Scope) : Source.Expr → Option Mapping
  | .dictionary items => do
    unless items.length ≤ 8 do none
    let fields ← items.mapM fun (key, value) => do
      let key ← key
      return (← Dictionary.argument? scope key, ← Dictionary.argument? scope value)
    return .display fields
  | source => (Dictionary.argument? scope source).map .operand

def groups? (scope : Scope) : List (ArgumentKind × Source.Expr) → Option (List Group)
  | [] => some []
  | (.keyword name, source) :: rest => do
    let value ← Dictionary.argument? scope source
    match ← groups? scope rest with
    | .explicit items :: tail => return .explicit ((name, value) :: items) :: tail
    | tail => return .explicit [(name, value)] :: tail
  | (.unpackMapping, source) :: rest => do
    return .spread (← mapping? scope source) :: (← groups? scope rest)
  | _ => none

/-- Named positionals precede keyword groups. A spread display is evaluated
and constructed before the merge; its source pairs are not call keywords. -/
def call? (scope : Scope) (collectors : List String) (statement : Stmt) : Option CallSite := do
  let some ⟨(destination, expr), _⟩ := Compile.Closure.Body.assignment? statement | none
  let some (.name callee, arguments) := KeywordCollector.call? expr | none
  unless collectors.contains callee && arguments.length ≤ 8 do none
  let _ ← globalReference? scope callee
  let _ ← globalReference? scope destination
  let named := arguments.filterMap fun | (.keyword name, _) => some name | _ => none
  unless decide named.Nodup do none
  let positional := arguments.takeWhile fun | (.positional, _) => true | _ => false
  let inputs ← positional.mapM fun (_, value) => Dictionary.argument? scope value
  let groups ← groups? scope (arguments.drop positional.length)
  return ⟨destination, callee, ⟨inputs, groups⟩⟩

inductive Expected where
  | atom (value : Core.Module.Dictionary.Atom)
  | tuple (contents : List Core.Module.Dictionary.Atom)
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
    | .tuple items =>
      if items.length ≤ 8 then (items.mapM Dictionary.atom?).map Expected.tuple else none
    | .dictionary display => (display.mapM Dictionary.entry?).map Expected.dictionary
    | source => (Dictionary.atom? source).map Expected.atom
  return ⟨callee, receiver, index, rhs⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector
