module

import Silmaril.Languages.Starlark.Frontend.Module.Thms
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot fileSlot)
open Lists (Address State)

public inductive AppendFailure where
  | receiver | argument | arity (count : Nat) | keyword | iterating
  deriving DecidableEq

public def AppendFailure.goMessage : AppendFailure → String
  | .receiver => "int has no .append field or method"
  | .argument => "len: value of type int has no len"
  | .arity count => s!"append: got {count} arguments, want 1"
  | .keyword => "append: unexpected keyword arguments"
  | .iterating => "cannot append to list during iteration"

public structure AppendControl where
  name : String
  source : String
  expected : Except AppendFailure Int
  target : List Int
  effects : Int

private def setup :=
  "# 雪\ntarget=[7]\nalias=target\nevents=[0]\n" ++
    "def note(mark,value):\n  events[0]=events[0]*10+mark\n  return value\n"

public def appendControls : List AppendControl := [
  ⟨"append-direct-live-receiver", setup ++
    "def receiver():\n  return note(1,alias)\ndef payload():\n  alias[0]=31\n  return note(2,9)\n" ++
    "result=receiver().append(payload())\nout=len(target) if result == None else 0",
    .ok 2, [31,9], 12⟩,
  ⟨"append-saved-survives-rebinding", setup ++
    "def run():\n  current=alias\n  saved=current.append\n  current=[]\n" ++
    "  current.append(8)\n  saved(note(1,9))\n  return current[0]*10+target[1]\nout=run()",
    .ok 89, [7,9], 1⟩,
  ⟨"append-returned-value-and-spread", setup ++
    "def pick():\n  return [target.append for i in [0]][0]\n" ++
    "saved=pick()\nsaved(*[note(1,9)], **{})\n" ++
    "other=[]\nchild=[45]\nother.append(child)\nchild[0]=8\n" ++
    "out=len(target)*10+other[0][0] if saved else 0",
    .ok 28, [7,9], 1⟩,
  ⟨"append-grouped-subscript-receiver", setup ++
    "(note(1,[alias])[0].append)(note(2,9))\nout=target[1]", .ok 9, [7,9], 12⟩,
  ⟨"append-receiver-error-before-arguments", setup ++
    "out=note(1,3).append(note(2,9))", .error .receiver, [7], 1⟩,
  ⟨"append-first-argument-error", setup ++
    "out=alias.append(len(note(1,9)),note(2,8))", .error .argument, [7], 1⟩,
  ⟨"append-extra-arguments-after-effects", setup ++
    "out=note(1,alias).append(note(2,9),note(3,8))", .error (.arity 2), [7], 123⟩,
  ⟨"append-missing-argument", setup ++
    "out=note(1,alias).append()", .error (.arity 0), [7], 1⟩,
  ⟨"append-saved-active-iterator", setup ++
    "saved=alias.append\ndef run():\n  for item in target:\n    saved(note(1,9))\n    break\n  return len(target)\nout=run()",
    .error .iterating, [7], 1⟩,
  ⟨"append-keywords-before-arity-and-guard", setup ++
    "def run():\n  for item in target:\n    alias.append(note(1,8),note(2,9),x=note(3,10))\n    break\n  return 0\nout=run()",
    .error .keyword, [7], 123⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def caller : State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : State).write (globalSlot "marker") (int 42)

private def failureMatches (address : Address) (expected : AppendFailure) : Lists.Error → Bool
  | .missingAttribute (.scalar (.int 3)) "append" => expected == .receiver
  | .builtinType .len (.scalar (.int 9)) => expected == .argument
  | .builtinArity (.listAppend bound) 1 1 supplied => bound == address && expected == .arity supplied
  | .builtinKeyword (.listAppend bound) "x" => bound == address && expected == .keyword
  | .activeIteration bound => bound == address && expected == .iterating
  | _ => false

private def runControl (control : AppendControl) : Bool := Id.run do
  let .ok parsed := parseUtf8 control.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let result := Modules.initializeModule resolved.program (fun _ => none) resolved.source caller
  let final := match result with | .ok _ state | .error _ state => state
  let frame := { final with slots := (Modules.enter resolved.source caller).slots }
  let value := frame.bindingValue ∘ globalSlot
  let .ok (.list target) := value "target" | return false
  let .ok (.list events) := value "events" | return false
  let reaches (frozen : Bool) :=
    final.heap[target]? == some ⟨.list (control.target.map int), frozen⟩ &&
    final.heap[events]? == some ⟨.list [int control.effects], frozen⟩
  return (value "alias").toOption == some (.list target) && final.iterators == caller.iterators &&
    (final.bindingValue (globalSlot "marker")).toOption == some (int 42) &&
    match control.expected, result with
    | .ok expected, .ok published _ =>
      published.exports.lookup "out" == some (int expected) && reaches true
    | .error expected, .error (.runtime actual) _ =>
      failureMatches target expected actual && (value "out").toOption.isNone && reaches false
    | _, _ => false

#guard appendControls.all runControl

public def appendProducerLabel := "methods"
public def appendProducer :=
  "def make():\n  return [7].append\nsaved=make()"
public def appendFrozenConsumer :=
  "load('methods','saved')\nevents=[0]\ndef payload():\n  events[0]=1\n  return [9]\nout=saved(payload())"

-- Only the bound value publishes the receiver. Applying it retains the
-- argument allocation and mutation even though the original list stays frozen.
#guard Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨appendProducer.toUTF8, []⟩, ⟨appendFrozenConsumer.toUTF8, [(appendProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  match prepared.load 1 ⟨caller, []⟩ with
  | .error (.initialization 1 (.runtime (.frozen target))) final =>
    let some producer := final.cache.lookup 0 | return false
    let some (.builtin (.listAppend bound)) := producer.exports.lookup "saved" | return false
    return target == bound && final.cache.map Prod.fst == [0] &&
      final.runtime.heap[target]? == some ⟨.list [int 7], true⟩ &&
      final.runtime.heap.toList.contains ⟨.list [int 1], false⟩ &&
      final.runtime.heap.toList.getLast? == some ⟨.list [int 9], false⟩ &&
      final.runtime.iterators == caller.iterators
  | _ => return false

public def appendIdentitySource :=
  "target=[]\na=target.append\nb=target.append\nout=1 if a == b else 0"

public def appendKeySource :=
  "target=[]\na=target.append\nb=target.append\nitems={a:11,b:22}\nout=items[a]+items[b]"

private def runtimeError (source : String) : Option Lists.Error := do
  let parsed ← (parseUtf8 source.toUTF8).toOption
  let .ok (.error (.runtime error) _) := parsed.run | none
  return error

#guard match runtimeError appendIdentitySource with
  | some (.comparisonType (.builtin (.listAppend left)) (.builtin (.listAppend right))) => left == right
  | _ => false

#guard match runtimeError "a=[].append\nout=[(a,)] == [(a,)]" with
  | some (.comparisonType (.builtin (.listAppend left)) (.builtin (.listAppend right))) => left == right
  | _ => false

#guard match runtimeError appendKeySource, runtimeError "a=[].append\nout={(a,):1}",
    runtimeError "a=[].append\nout=a in {}" with
  | some (.unhashableKey (.builtin (.listAppend _))), some (.unhashableKey (.tuple _)),
      some (.unhashableKey (.builtin (.listAppend _))) => true
  | _, _, _ => false

#guard (parseUtf8 "xs=[]\nxs.clear()".toUTF8).isOk == false &&
  (parseUtf8 "xs=[]\nxs.append=0".toUTF8).isOk == false

end Silmaril.Languages.Starlark.Frontend.Module
