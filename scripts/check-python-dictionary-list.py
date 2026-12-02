# SPDX-License-Identifier: MIT
"""Compare checked ordered dictionary-key snapshots with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


READS = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-reads.py")))
CALLBACK = READS["CALLBACK"]
STOCK = READS["STOCK"]
Case = READS["Case"]
PIN = f'{READS["DIRECTORY"]}/dict-list.py'
PIN_SHA = "7e939d52f39afc0f628e0caac5a41c04f729f0c0bd1acf2eeb7d715b09cc073e"
TUPLE_PIN = "tests/python/programs/original/lambda-py/python-reference/tuple/tuple-to-list.py"
TUPLE_PIN_SHA = "afbacce1e8da7ed7ebf67d9d68385f23b5db47e386ff20824891b109543d4418"

LEAN = READS["LEAN"] + """
private def listSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let space := readSeed placement
  let binding := ("list", Value.builtin .list)
  match placement with
  | .builtin => { space with builtins := binding :: space.builtins }
  | .preamble => { space with moduleGlobals := binding :: space.moduleGlobals }

private def keys (address : Nat) (contents : List Core.Module.TupleDispatch.Element) : Value :=
  .flatList ⟨address, contents⟩

private def keyText (name : String) : Core.Module.TupleDispatch.Element :=
  .text (Core.Text.ofString name)

private def verifyLists (source : Source.Module) (ordinary : Completion)
    (completion : Except Seeded.ModuleFailure Unit) (invocations : Nat)
    (cells : List Value) (bindings : Bindings) (calls : List (String × Result × Option Raised))
    (absent : List String := []) : Bool :=
  verifyCells source ordinary completion invocations (some (.int 37) :: cells.map some)
    bindings calls absent listSeed
"""


def cases(pin, tuple_pin):
    yield Case("unchanged dict-list pin", pin, """
private def contents := [keyText "a", keyText "b"]

#guard verifyLists pythonSource .normal (.ok ()) 2
  [.dictionaryData [], keys 2 [], keys 3 [], .dictionaryData [textEntry "a" 1, textEntry "b" 2],
   keys 5 contents, keys 6 contents]
  [("d1", .dictionary ⟨1⟩), ("d2", .dictionary ⟨4⟩)]
  [("list", .ok (keys 2 []), none), ("___assertEqual", .ok .none, none),
   ("list", .ok (keys 6 contents), none), ("___assertEqual", .ok .none, none)]

#guard
  match compile pythonSource with
  | .error _ => false
  | .ok compiled =>
    let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
    let ordinary := match state with
      | .finished residual (.raised (.nameError "___assertEqual")) =>
        heapView residual.heap == [some (.dictionaryData [])]
      | _ => false
    ordinary &&
      (Seeded.run .empty compiled).completion == .error (.raised (.runtime (.nameError "___assertEqual"))) &&
      [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
        let result := Seeded.run (Seeded.legacySeed placement) compiled
        result.completion == .error (.raised (.runtime (.nameError "list"))) &&
          heapView result.heap == [some (.dictionaryData [])]
""")
    yield Case("fresh snapshot uses saved stock descriptor and live ordered keys", """d = {True: 2, 'a': 3}
alias = d
make = list
first = make(alias)
list = None
alias[1] = 5
del alias['a']
alias['b'] = 6
second = make(alias)
third = make(alias)
___assertEqual(first, [True, 'a'])
___assertEqual(second, [True, 'b'])
""", """
private def original := [.scalar (.bool true), keyText "a"]
private def updated := [.scalar (.bool true), keyText "b"]
private def firstKey : Core.Module.Dictionary.Entry := (.scalar (.bool true), .scalar (.int 5))

#guard verifyLists pythonSource .normal (.ok ()) 8
  [.dictionaryData [firstKey, textEntry "b" 6], keys 2 original, keys 3 updated, keys 4 updated,
   keys 5 original, keys 6 updated]
  [("d", .dictionary ⟨1⟩), ("alias", .dictionary ⟨1⟩), ("make", .builtin .list),
   ("first", keys 2 original), ("second", keys 3 updated), ("third", keys 4 updated), ("list", .none)]
  [("make", .ok (keys 2 original), none), ("make", .ok (keys 3 updated), none),
   ("make", .ok (keys 4 updated), none), ("___assertEqual", .ok .none, none),
   ("___assertEqual", .ok .none, none)]
""")
    yield Case("equality mismatch preserves both lists", """d = {'λ': 2, 'a': 3}
___assertEqual(list(d), ['a', 'λ'])
late = 3
""", """
private def failure : RuntimeError := .raisedInstance (.assertionListPair ⟨2⟩ ⟨3⟩)
private def lhs := [keyText "λ", keyText "a"]
private def rhs := [keyText "a", keyText "λ"]

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [textEntry "λ" 2, textEntry "a" 3], keys 2 lhs, keys 3 rhs] [("d", .dictionary ⟨1⟩)]
  [("list", .ok (keys 2 lhs), none), ("___assertEqual", .error (.raised (.runtime failure)), none)] ["late"]
""")
    yield Case("arity failure keeps argument writes and allocates no list", """d = {'a': 1}
list(d, d.clear())
late = 3
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "list expected at most 1 argument, got 2"

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData []] [("d", .dictionary ⟨1⟩)]
  [("d.clear", .ok .none, none), ("list", .error (.raised (.runtime failure)), none)] ["late"]
""")
    yield Case("zero arguments and noniterable scalar", """empty = list()
scalar = None
list(scalar)
late = 3
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "'NoneType' object is not iterable"

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 2
  [keys 1 []] [("empty", keys 1 []), ("scalar", .none)]
  [("list", .ok (keys 1 []), none), ("list", .error (.raised (.runtime failure)), none)] ["late"]
""")

    yield Case("unchanged tuple conversion stays outside the profile", tuple_pin, """
#guard verifyLists pythonSource (.executorFault .unsupportedPreparedCall) (.error .unsupported) 1 [] []
  [("list", .error .unsupported, none)] ["l"]
""")

def audit(case, definitions):
    for placement in (False, True):
        error, scope, _, _ = CALLBACK["execute"](case.source, definitions, placement, list=list, type=type)
        match case.label:
            case "unchanged dict-list pin":
                assert error is None and scope["d1"] == {} and list(scope["d2"]) == ["a", "b"]
            case "fresh snapshot uses saved stock descriptor and live ordered keys":
                first, second, third = (scope[key] for key in ("first", "second", "third"))
                assert error is None and first == [True, "a"] and second == third == [True, "b"]
                assert type(second[0]) is bool and second is not third
                assert scope["d"] is scope["alias"] and list(scope["alias"].items()) == [(True, 5), ("b", 6)]
                assert scope["make"] is list and scope["list"] is None
            case "equality mismatch preserves both lists":
                assert type(error) is AssertionError and error.args == ((["λ", "a"], ["a", "λ"]),)
                assert "late" not in scope
            case "arity failure keeps argument writes and allocates no list":
                assert type(error) is TypeError and error.args == ("list expected at most 1 argument, got 2",)
                assert scope["d"] == {} and "late" not in scope
            case "zero arguments and noniterable scalar":
                assert type(error) is TypeError and error.args == ("'NoneType' object is not iterable",)
                assert scope["empty"] == [] and "late" not in scope
            case "unchanged tuple conversion stays outside the profile":
                assert error is None and type(scope["l"]) is list and scope["l"] == [1, 2, 3]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pin = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, PIN_SHA)
    tuple_pin = STOCK["SUITE"]["pinned_source"](args.upstream, TUPLE_PIN, TUPLE_PIN_SHA)
    suite = list(cases(pin, tuple_pin))
    definitions = CALLBACK["helpers"](args.upstream)
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                            [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pin": PIN, "sha256": PIN_SHA,
                      "placements": ["builtin", "preamble"], "checks": [case.label for case in suite],
                      "whole_pin": "normal", "tuple_pin": TUPLE_PIN, "tuple_sha256": TUPLE_PIN_SHA,
                      "tuple_conversion": "unsupported"}))


if __name__ == "__main__":
    main()
