# SPDX-License-Identifier: MIT
"""Compare literal dictionary receivers and live stock view calls with CPython."""

import argparse
import ast
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


ITEMS = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-items.py")))
CALLBACK = ITEMS["CALLBACK"]
STOCK = ITEMS["STOCK"]
Case = ITEMS["Case"]
DIRECTORY = Path(ITEMS["PIN"]).parent
PINS = {
    "keys": ("dict-set-keys.py", "c55e87d987a919ec4a229dd09c4579bc0df3026e08f71d77a2889c86933e0ec0"),
    "items": ("dict-values-set.py", "82541b7f1bbd99c9013905e60cb7adeb001c902133ac502d671bd27668a96ab1"),
}

LEAN = ITEMS["LEAN"] + """
private def diagonal (keys : List Int) : List Core.Module.Dictionary.Entry :=
  keys.map fun key => (number key, number key)

private def unsupportedReceiver (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source (.scalar .expressionProfile)) => true
  | _ => false

private def fixedPrefix (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (_, execution) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished reached .normal := execution | return false
  let spaces := [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble]
  return reached.heap.next == 6 && spaces.all fun space =>
    let result := Seeded.run space compiled
    result.completion.isOk && heapView result.heap == heapView reached.heap

private def liveAlias (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let reached := Seeded.run (keysSeed .preamble) compiled startingHeap
  let some (.dictionaryView identity) := reached.residual.lookupGlobal "again" | return false
  let some (.items, object) := reached.heap.dictionaryView? identity | return false
  let some changed := reached.heap.write ⟨object.address⟩ (.dictionaryData [textEntry "later" 8]) | return false
  let .ok (.stockSet result) residual := Core.Closure.Executor.invokeStockSet .ordinary changed some
    [Core.Closure.Value.dictionaryView identity] | return false
  return residual.stockSetMembers? result == some [.tuple [atom "later", number 8]] &&
    residual.stockSetMembers? ⟨4⟩ == some [.tuple [.scalar (.bool true), atom "last"], .tuple [number 3, atom "three"]]
"""


def cases(pins):
    for kind, pin in pins.items():
        lines = pin.splitlines(keepends=True)
        yield Case(f"unchanged {kind} receiver prefix", "".join(lines[:3]), f"""
#guard verifyKeys pythonSource .normal (.ok ()) 3
  [.dictionaryData (diagonal [1, 2]), .dictionaryViewData .{kind} ⟨1⟩,
   .dictionaryData (diagonal [1, 2, 3]), .dictionaryViewData .{kind} ⟨3⟩,
   .dictionaryData (diagonal [4]), .dictionaryViewData .{kind} ⟨5⟩]
  [("k1", .dictionaryView ⟨2⟩), ("k2", .dictionaryView ⟨4⟩), ("k3", .dictionaryView ⟨6⟩)]
  [("dict.{kind}", .ok (.dictionaryView ⟨2⟩), none), ("dict.{kind}", .ok (.dictionaryView ⟨4⟩), none),
   ("dict.{kind}", .ok (.dictionaryView ⟨6⟩), none)]
#guard fixedPrefix pythonSource
""")
        yield Case(f"{kind} stops at the first subtraction", "".join(lines[:5]), """
#guard unsupportedReceiver pythonSource
""")
        yield Case(f"{kind} full pin stays outside scope", pin, """
#guard unsupportedReceiver pythonSource
""")
    yield Case("saved literal receiver stays live through two views", """saved = {True: 'first', 1: 'last', 3: 'three'}.items
view = saved()
again = saved()
first = set(view)
view = {7: 'new'}.items()
second = set(again)
""", """
private def kept : Core.Module.Dictionary.Atom := .scalar (.bool true)
private def contents : List Core.Module.StockSet.Member :=
  [.tuple [kept, atom "last"], .tuple [number 3, atom "three"]]

#guard verifyKeys pythonSource .normal (.ok ()) 5
  [.dictionaryData [(kept, atom "last"), (number 3, atom "three")],
   .dictionaryViewData .items ⟨1⟩, .dictionaryViewData .items ⟨1⟩, .stockSetData contents,
   .dictionaryData [(number 7, atom "new")], .dictionaryViewData .items ⟨5⟩, .stockSetData contents]
  [("saved", .boundDictionary .items ⟨1⟩), ("again", .dictionaryView ⟨3⟩), ("first", .stockSet ⟨4⟩),
   ("view", .dictionaryView ⟨6⟩), ("second", .stockSet ⟨7⟩)]
  [("saved", .ok (.dictionaryView ⟨2⟩), none), ("saved", .ok (.dictionaryView ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨4⟩), none), ("dict.items", .ok (.dictionaryView ⟨6⟩), none),
   ("set", .ok (.stockSet ⟨7⟩), none)]

#guard liveAlias pythonSource
""")
    yield Case("literal values receiver in a nested argument call", """___assertEqual(set({1: 2}.values()), {2})
""", """
#guard verifyKeys pythonSource .normal (.ok ()) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryViewData .values ⟨1⟩,
   .stockSetData [.atom (number 2)], .stockSetData [.atom (number 2)]] []
  [("dict.values", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("___assertEqual", .ok .none, none)]
""")
    yield Case("literal receiver before reached argument effect and arity failure", """side = {1: 2}
{2: 3}.items(side.clear())
late = 7
""", """
#guard verifyKeys pythonSource (.raised itemsArity) (.error (.raised (.runtime itemsArity))) 1
  [.dictionaryData [], .dictionaryData [(number 2, number 3)]] [("side", .dictionary ⟨1⟩)]
  [("side.clear", .ok .none, none), ("dict.items", .error (.raised (.runtime itemsArity)), none)] ["late"]
""")
    yield Case("literal receiver allocates before a literal argument call", """{2: 3}.items({4: 5}.keys())
late = 7
""", """
#guard verifyKeys pythonSource (.raised itemsArity) (.error (.raised (.runtime itemsArity))) 1
  [.dictionaryData [(number 2, number 3)], .dictionaryData [(number 4, number 5)],
   .dictionaryViewData .keys ⟨2⟩] []
  [("dict.keys", .ok (.dictionaryView ⟨3⟩), none),
   ("dict.items", .error (.raised (.runtime itemsArity)), none)] ["late"]
""")
    yield Case("argument lookup failure retains the allocated receiver", """view = {'a': 1}.keys(missing)
late = 7
""", """
private def missing : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised missing) (.error (.raised (.runtime missing))) 1
  [.dictionaryData [textEntry "a" 1]] [] [] ["view", "late"]
""")
    yield Case("outer callee lookup skips literal receiver allocation", """missing({1: 2}.keys())
late = 7
""", """
private def missing : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised missing) (.error (.raised (.runtime missing))) 1 [] [] [] ["late"]
""")
    yield Case("computed dictionary key stays outside the literal profile", """key = 1
view = {key: 2}.keys()
""", """
#guard unsupportedReceiver pythonSource
""")


def audit(case, definitions):
    for placement in (False, True):
        error, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("items", "keys", "values", "clear"), set=set)
        if case.label.startswith(("keys ", "items ", "unchanged ")):
            assert error is None and not failures
            kind = case.label.split()[1] if case.label.startswith("unchanged ") else case.label.split()[0]
            expected = ([1, 2], [1, 2, 3], [4])
            if kind == "items":
                expected = tuple([(key, key) for key in keys] for keys in expected)
            for name, contents in zip(("k1", "k2", "k3"), expected, strict=True):
                assert type(scope[name]) is type(getattr({}, kind)())
                assert list(scope[name]) == contents
            assert [event for event, _ in calls] == ["c_return"] * 3
            continue
        match case.label:
            case "saved literal receiver stays live through two views":
                assert error is None
                pairs = {(True, "last"), (3, "three")}
                assert scope["first"] == scope["second"] == pairs and scope["first"] is not scope["second"]
                original = scope["saved"].__self__
                assert list(original.items()) == [(True, "last"), (3, "three")]
                assert type(next(iter(original))) is bool
                assert calls[0][1] is calls[1][1] is original and calls[2][1] is not original
                original.clear()
                original["later"] = 8
                assert set(scope["again"]) == {("later", 8)}
                assert set(scope["view"]) == {(7, "new")} and scope["first"] == pairs
            case "literal values receiver in a nested argument call":
                assert error is None and calls == [("c_return", {1: 2})]
            case "literal receiver before reached argument effect and arity failure":
                assert type(error) is TypeError and error.args == ("dict.items() takes no arguments (1 given)",)
                assert calls == [("c_return", scope["side"]), ("c_exception", {2: 3})]
                assert scope["side"] == {} and "late" not in scope
            case "literal receiver allocates before a literal argument call":
                assert type(error) is TypeError and error.args == ("dict.items() takes no arguments (1 given)",)
                assert calls == [("c_return", {4: 5}), ("c_exception", {2: 3})] and "late" not in scope
            case "argument lookup failure retains the allocated receiver":
                assert type(error) is NameError and error.name == "missing"
                assert not calls and "view" not in scope and "late" not in scope
            case "outer callee lookup skips literal receiver allocation":
                assert type(error) is NameError and error.name == "missing"
                assert not calls and "late" not in scope
            case "computed dictionary key stays outside the literal profile":
                assert error is None and list(scope["view"]) == [1]


def algebra_inventory(pin):
    return [(node.lineno, type(node.op).__name__) for node in ast.walk(ast.parse(pin))
            if isinstance(node, ast.BinOp)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pins = {kind: STOCK["SUITE"]["pinned_source"](args.upstream, str(DIRECTORY / name), digest)
            for kind, (name, digest) in PINS.items()}
    inventory = {kind: algebra_inventory(pin) for kind, pin in pins.items()}
    assert all(operators == [(5, "Sub"), (6, "Sub"), (7, "Sub"), (8, "Sub"), (9, "BitAnd"),
                             (10, "BitAnd"), (11, "BitOr"), (12, "BitXor"), (13, "BitXor")]
               for operators in inventory.values())
    suite = list(cases(pins))
    definitions = CALLBACK["helpers"](args.upstream)
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                            [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS, "algebra": inventory,
                      "placements": ["builtin", "preamble"], "checks": [case.label for case in suite],
                      "receiver_prefix": "normal", "checked_cutoff": 5}))


if __name__ == "__main__":
    main()
