module

public import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

private def inLoop (expression : String) : String :=
  "def run():\n  for key in target:\n    value=" ++ expression ++
    "\n    break\n  return value\nout=run()"

public def dictMutationControls : List DictMethodControl := [
  ⟨"dict-pop-saved-live-after-default-effects", setup ++
    "def fallback():\n  alias[7]=31\n  return note(3,99)\n" ++
    "def run():\n  current=target\n  saved=note(1,current).pop\n  current={7:75}\n" ++
    "  return saved(note(2,7),fallback())*10+current[7]\nout=run()",
    .ok 385, [(2,3)], 123⟩,
  ⟨"dict-pop-survivor-and-reinsert-order", setup ++
    "alias[9]=40\nremoved=target.pop(note(1,2.0))\nalias[2]=44\nkeys=list(target.keys())\n" ++
    "out=removed if keys==[7,9,2] else 0", .ok 3, [(7,8),(9,40),(2,44)], 1⟩,
  ⟨"dict-pop-shares-removed-child", setup ++
    "child=[7]\nother={0:child}\nitem=other.pop(0,[9])\nitem[0]=41\nout=child[0]+len(other)",
    .ok 41, rows, 0⟩,
  ⟨"dict-pop-miss-keeps-default-reference", setup ++
    "fallback=[8]\nitem=alias.pop(note(1,9),fallback)\nitem[0]=41\nout=fallback[0]",
    .ok 41, rows, 1⟩,
  ⟨"dict-pop-none-hit-and-explicit-none-default", setup ++
    "other={0:None}\none=other.pop(0,note(1,99))\ntwo=other.pop(0,None)\n" ++
    "out=7 if one==None and two==None and len(other)==0 else 0", .ok 7, rows, 1⟩,
  ⟨"dict-pop-missing-without-default", setup ++ "out=alias.pop(note(1,9))",
    .error (.missingPop 9), rows, 1⟩,
  ⟨"dict-pop-unhashable-after-clear", setup ++ "alias.clear()\nout=alias.pop(note(1,[]),note(2,99))",
    .error (.unhashable .pop), [], 12⟩,
  ⟨"dict-pop-active-hit", setup ++ inLoop "alias.pop(note(1,7))", .error (.iterating .pop), rows, 1⟩,
  ⟨"dict-pop-active-miss-with-default", setup ++ inLoop "alias.pop(note(1,9),note(2,41))",
    .error (.iterating .pop), rows, 12⟩,
  ⟨"dict-pop-active-guard-before-bad-key", setup ++ inLoop "alias.pop(note(1,[]),note(2,41))",
    .error (.iterating .pop), rows, 12⟩,
  ⟨"dict-pop-arity-before-active-guard", setup ++ inLoop "alias.pop(note(1,[]),note(2,8),note(3,9))",
    .error (.arity .pop 3), rows, 123⟩,
  ⟨"dict-pop-missing-argument", setup ++ "out=note(1,alias).pop()", .error (.arity .pop 0), rows, 1⟩,
  ⟨"dict-setdefault-saved-inserts-at-end", setup ++
    "def run():\n  current=alias\n  saved=note(1,current).setdefault\n  current={7:75}\n" ++
    "  result=saved(*[note(2,9),note(3,41)], **{})\n" ++
    "  return result+current[7] if list(target.keys())==[7,2,9] else 0\nout=run()",
    .ok 116, [(7,8),(2,3),(9,41)], 123⟩,
  ⟨"dict-setdefault-numeric-alias-hit", setup ++ "out=alias.setdefault(note(1,7.0),note(2,41))",
    .ok 8, rows, 12⟩,
  ⟨"dict-setdefault-reads-insertion-by-default", setup ++
    "def fallback():\n  alias[9]=41\n  return note(2,99)\nout=alias.setdefault(note(1,9),fallback())",
    .ok 41, [(7,8),(2,3),(9,41)], 12⟩,
  ⟨"dict-setdefault-shares-inserted-default", setup ++
    "child=[7]\nother={}\nitem=other.setdefault(0,child)\nitem[0]=41\nout=other[0][0]+child[0]",
    .ok 82, rows, 0⟩,
  ⟨"dict-setdefault-omitted-default-and-none-hit", setup ++
    "other={}\none=other.setdefault(0)\ntwo=other.setdefault(0,note(1,99))\n" ++
    "out=7 if one==None and two==None and len(other)==1 else 0",
    .ok 7, rows, 1⟩,
  ⟨"dict-setdefault-active-hit", setup ++ inLoop "alias.setdefault(note(1,7),note(2,41))",
    .ok 8, rows, 12⟩,
  ⟨"dict-setdefault-active-miss", setup ++ inLoop "alias.setdefault(note(1,9),note(2,41))",
    .error (.iterating .setdefault), rows, 12⟩,
  ⟨"dict-setdefault-active-bad-key-before-guard", setup ++ inLoop "alias.setdefault(note(1,[]),note(2,41))",
    .error (.unhashable .setdefault), rows, 12⟩,
  ⟨"dict-setdefault-keywords-before-arity-and-hash", setup ++
    "out=alias.setdefault(note(1,[]),note(2,8),note(3,9),x=note(4,10))",
    .error (.keyword .setdefault), rows, 1234⟩,
  ⟨"dict-setdefault-operand-error-before-lookup", setup ++ "out=note(1,alias).setdefault(len(note(2,9)),note(3,41))",
    .error .operand, rows, 12⟩]

#guard dictMutationControls.all runControl

public def frozenDictMutationControls : List FrozenDictControl := [
  ⟨"dict-pop-frozen-hit", .pop, frozenSetup ++ "out=saved(note(1,7))", .frozen .pop, false⟩,
  ⟨"dict-pop-frozen-miss-with-default", .pop, frozenSetup ++ "out=saved(9,note(1,[9]))",
    .frozen .pop, true⟩,
  ⟨"dict-pop-frozen-guard-before-bad-key", .pop, frozenSetup ++ "out=saved(note(1,[]),99)",
    .frozen .pop, false⟩,
  ⟨"dict-setdefault-frozen-hit", .setdefault, "load('dictionary_methods','saved')\nout=saved(7,99)",
    .published 37, false⟩,
  ⟨"dict-setdefault-frozen-miss", .setdefault, frozenSetup ++ "out=saved(9,note(1,[9]))",
    .frozen .setdefault, true⟩,
  ⟨"dict-setdefault-frozen-bad-key-before-guard", .setdefault, frozenSetup ++ "out=saved(note(1,[]),99)",
    .rejected (.unhashable .setdefault), false⟩]

#guard frozenDictMutationControls.all frozenReached

public def emptyPopSource := "table={}\nout=table.pop([],42)"
public def deepPopSource := dictionaryDeepGetSource.replace "table.get(" "table.pop("

#guard match runUtf8 deepPopSource.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 37)
  | _ => false

public def excludedListPopSource := "xs=[7]\nout=xs.pop()"

-- Go skips hashing on deletion from a never-initialized table. The
-- canonical dictionary has ordered rows and validates every reached key.
#guard match runtimeError emptyPopSource, runtimeError excludedListPopSource with
  | some (.unhashableKey (.list _)), some (.unsupportedAttribute (.list _) "pop") => true
  | _, _ => false

#guard ([.pop, .setdefault] : List Lists.Attribute).all fun selector =>
  let select := "a={7:8}." ++ selector.name ++ "\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin left) (.builtin right)), some (.unhashableKey (.tuple _)) =>
    left == right && left.name == selector.name
  | _, _ => false

#guard (parseUtf8 "table={}\ntable.setdefault=0".toUTF8).isOk == false

end Silmaril.Languages.Starlark.Frontend.Module
