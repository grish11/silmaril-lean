# SPDX-License-Identifier: MIT
"""Compare live exact lists and selected legacy pins with CPython."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


INDEX = runpy.run_path(str(Path(__file__).with_name("check-python-sequence-index.py")))
STOCK = INDEX["STOCK"]
Case = INDEX["Case"]
PINS = {
    "testlists9.py": "441eb6a8ad4e7ad47ec224c3eb39d8e970c00cc6a23e9837aa30c92b7882b0c6",
    "testlists10.py": "06e876acb6b271c368ad78103e1fe4be73a91be72efe931d077937767cb8addb",
    "testlists11.py": "11d13454ba9d49d418ef26ce6eb1827628e6d768df62393f623de85e90ff2c30",
    "simple-extend.py": "64730d2fc333b342ffd5665646bd40f0213c9fc2d9304c48b3ff0331b885d0a6",
    "simple-append.py": "da1dd22b9cb9a9b249a1e2c4e274487560580521a61bac68cc773660845c7225",
    "test_list_assign.py": "41d27dce71a371631618e0041cf8bc49acbb03d2a7710b6cf50b585e6ababfbe",
}

LEAN = INDEX["LEAN"] + """
private def typeSpace (placement : Seeded.SeedPlacement) : Namespace :=
  let binding := ("TypeError", Value.exceptionClass .typeError)
  match placement with
  | .builtin => ⟨[], [binding]⟩
  | .preamble => ⟨[binding], []⟩

private def noSpace (_ : Seeded.SeedPlacement) : Namespace := .empty

private def listCell (address : Nat) (items : List Core.Module.TupleDispatch.Element) : Value :=
  .flatList ⟨address, items⟩

private def atom (value : String) : Core.Module.TupleDispatch.Element :=
  .text (Core.Text.ofString value)

private def appendMembers (child : Nat) : List Core.Closure.ListMember :=
  ([1, 2, 3, 4] : List Int).map (fun n => .atom (.int n)) ++ [.list ⟨child, []⟩]

private def cycleUnsupported (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let initial := State.ready (seed .empty) compiled.instructions
  let (_, .finished reached (.executorFault .unsupportedPreparedCall)) :=
    runPrefix compiled.table 512 initial | return false
  let seeded := Seeded.run .empty compiled
  return seeded.completion == .error .unsupported && countProjected compiled.table rows 512 initial == some 2 &&
    heapView reached.heap == [some (flatListCell 0 [])] && heapView seeded.heap == heapView reached.heap

private def notAdmitted (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source _) => true
  | _ => false
"""


def cases(pins):
    yield Case("unchanged simple append pin", pins["simple-append.py"], """
#guard verifyIndex pythonSource none 5 [flatListCell 0 [4, 5], flatListCell 1 [4], flatListCell 2 [4, 5]]
  [("l", flatListCell 0 [])] [] true Seeded.legacySeed 2
#guard verifyIndex pythonSource (some (.nameError "___assertEqual")) 3
  [flatListCell 0 [4]] [("l", flatListCell 0 [])] [] true noSpace
""", {"l": [4, 5]})
    yield Case("unchanged simple extend pin", pins["simple-extend.py"], """
#guard verifyIndex pythonSource none 7
  [flatListCell 0 [4, 5, 6], flatListCell 1 [], flatListCell 2 [], flatListCell 3 [4],
   flatListCell 4 [4], flatListCell 5 [5, 6], flatListCell 6 [4, 5, 6]]
  [("l", flatListCell 0 [])] [] true Seeded.legacySeed 3
#guard verifyIndex pythonSource (some (.nameError "___assertEqual")) 3
  [flatListCell 0 [], flatListCell 1 []] [("l", flatListCell 0 [])] [] true noSpace
""", {"l": [4, 5, 6]})
    yield Case("unchanged list assignment pin", pins["test_list_assign.py"], """
#guard verifyIndex pythonSource none 3 [flatListCell 0 [4, 2], flatListCell 1 [4, 2]]
  [("l", flatListCell 0 [1, 2])] [] true noSpace
#guard verifyIndex pythonSource none 3 [flatListCell 0 [4, 2], flatListCell 1 [4, 2]]
  [("l", flatListCell 0 [1, 2])] [] true Seeded.legacySeed
""", {"l": [4, 2]})
    yield Case("unchanged extend pin", pins["testlists9.py"], """
#guard verifyIndex pythonSource none 4 [flatListCell 0 [1, 2, 3, 4, 5, 6], flatListCell 1 [1, 2, 3, 4, 5, 6]]
  [("x", flatListCell 0 [1, 2, 3]), ("y", .int 5)] [] true typeSpace
#guard verifyIndex pythonSource (some (.nameError "TypeError")) 4
  [flatListCell 0 [1, 2, 3, 4, 5, 6], flatListCell 1 [1, 2, 3, 4, 5, 6]]
  [("x", flatListCell 0 [1, 2, 3])] ["y"] true noSpace
""", {"x": [1, 2, 3, 4, 5, 6], "y": 5})
    yield Case("flat append prefix", "".join(pins["testlists10.py"].splitlines(keepends=True)[:3]), """
#guard verifyIndex pythonSource none 3 [flatListCell 0 [1, 2, 3, 4], flatListCell 1 [1, 2, 3, 4]]
  [("x", flatListCell 0 [1, 2, 3])] [] true noSpace
""", {"x": [1, 2, 3, 4]})
    yield Case("nested append prefix", "".join(pins["testlists10.py"].splitlines(keepends=True)[:4]), """
#guard verifyIndex pythonSource none 4
  [.nestedListData ⟨0, [.int 1, .int 2, .int 3]⟩ (appendMembers 2), flatListCell 1 [1, 2, 3, 4], flatListCell 2 []]
  [("x", flatListCell 0 [1, 2, 3])] [] true noSpace
""", {"x": [1, 2, 3, 4, []]})
    yield Case("unchanged nested append pin", pins["testlists10.py"], """
private def expectedHeap : List Value :=
  [.nestedListData ⟨0, [.int 1, .int 2, .int 3]⟩ (appendMembers 2), flatListCell 1 [1, 2, 3, 4],
   flatListCell 2 [], flatListCell 3 [], .nestedListData ⟨4, []⟩ (appendMembers 3)]
#guard verifyIndex pythonSource none 5 expectedHeap
  [("x", flatListCell 0 [1, 2, 3])] [] true noSpace
#guard verifyIndex pythonSource none 5 expectedHeap
  [("x", flatListCell 0 [1, 2, 3])] [] true Seeded.legacySeed
""", {"x": [1, 2, 3, 4, []]})
    yield Case("indexed store prefix", "".join(pins["testlists11.py"].splitlines(keepends=True)[:5]), """
private def contents : List Core.Module.TupleDispatch.Element := [atom "1", .int 2, .int 3, atom "4", .int 5]
#guard verifyIndex pythonSource none 4 [listCell 0 contents, listCell 1 contents]
  [("x", flatListCell 0 [1, 2, 3, 4, 5])] [] true noSpace
""", {"x": ["1", 2, 3, "4", 5]})
    protected = "".join(pins["testlists11.py"].splitlines(keepends=True)[:8]) + "  pass\n"
    yield Case("protected indexed store cutoff", protected, """
#guard notAdmitted pythonSource
""", {"x": ["1", 2, 3, "4", 5]})
    yield Case("unchanged store pin has nested handlers", pins["testlists11.py"], """
#guard notAdmitted pythonSource
""", {"x": ["1", 2, 3, "4", 5], "y": 5})
    yield Case("fresh bindings and aliased self-extension", """\
a = [1, 2]
alias = a
a = [1, 2]
alias.extend(alias)
returned = alias.append("tail")
alias[-1] = 9
a[0] = 8
read = alias[-1]
assert alias == [True, 2, 1, 2, 9]
assert a == [8, 2]
""", """
#guard verifyIndex pythonSource none 9
  [flatListCell 0 [1, 2, 1, 2, 9], flatListCell 1 [8, 2],
   listCell 2 [.bool true, .int 2, .int 1, .int 2, .int 9], flatListCell 3 [8, 2]]
  [("alias", flatListCell 0 [1, 2]), ("a", flatListCell 1 [1, 2]), ("read", .int 9), ("returned", .none)] [] true noSpace
""", {"a": [8, 2], "alias": [1, 2, 1, 2, 9], "read": 9, "returned": None})
    yield Case("nested references follow child mutation after rebinding", """\
child = [2]
parent = [1]
parent.append(child)
alias = parent[-1]
child = [9]
alias.append(3)
assert parent == [True, [2, 3]]
fresh = [1, [2, 3]]
view = fresh[1]
view[0] = 7
assert fresh == [1, [7, 3]]
assert parent == [1, [2, 3]]
""", """
#guard verifyIndex pythonSource none 12 []
  [("alias", flatListCell 0 [2]), ("parent", flatListCell 1 [1]), ("child", flatListCell 2 [9]),
   ("fresh", flatListCell 6 []), ("view", flatListCell 5 [2, 3])] [] false noSpace
""", {"parent": [1, [2, 3]], "alias": [2, 3], "child": [9], "fresh": [1, [7, 3]], "view": [7, 3]})
    yield Case("different reached child contents fail equality", """\
x = [[1]]
child = x[0]
child.append(2)
assert x == [[1]]
late = 1
""", """
#guard verifyIndex pythonSource (some .assertionError) 4
  [flatListCell 0 [1, 2], .nestedListData ⟨1, []⟩ [.list ⟨0, [.int 1]⟩],
   flatListCell 2 [1], .nestedListData ⟨3, []⟩ [.list ⟨2, [.int 1]⟩]]
  [("x", flatListCell 1 []), ("child", flatListCell 0 [1])] ["late"] true noSpace
""", {"x": [[1, 2]], "child": [1, 2]}, (AssertionError, ""), ("late",))
    yield Case("nested display failure preserves earlier allocation and write", """\
a = [1]
a.append(2)
value = [[], missing]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 3
  [flatListCell 0 [1, 2], flatListCell 1 []] [("a", flatListCell 0 [1])] ["value", "late"] true noSpace
""", {"a": [1, 2]}, (NameError, "name 'missing' is not defined"), ("value", "late"))
    yield Case("failed element skips later child allocation", """\
value = [missing, []]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [] [] ["value", "late"] true noSpace
""", {}, (NameError, "name 'missing' is not defined"), ("value", "late"))
    yield Case("receiver failure skips append child allocation", """\
missing.append([])
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [] [] ["late"] true noSpace
""", {}, (NameError, "name 'missing' is not defined"), ("late",))
    yield Case("cycle outside the admitted operation", """\
a = []
a.append(a)
""", """
#guard cycleUnsupported pythonSource
""", {})
    yield Case("stock extend rejects scalar and retains prior write", """\
a = [1]
alias = a
alias.append(2)
a.extend(5)
late = 1
""", """
private def failure := Core.Closure.Class.typeError "'int' object is not iterable"
#guard verifyIndex pythonSource (some failure) 3 [flatListCell 0 [1, 2]]
  [("a", flatListCell 0 [1]), ("alias", flatListCell 0 [1])] ["late"] true noSpace
""", {"a": [1, 2], "alias": [1, 2]}, (TypeError, "'int' object is not iterable"), ("late",))
    yield Case("failed store keeps earlier write", """\
a = [1]
a[0] = 3
a[-2] = 4
late = 1
""", """
#guard verifyIndex pythonSource (some (indexError "list assignment index out of range")) 3
  [flatListCell 0 [3]] [("a", flatListCell 0 [1])] ["late"] true noSpace
""", {"a": [3]}, (IndexError, "list assignment index out of range"), ("late",))
    yield Case("store RHS lookup precedes receiver and index", """\
a = [1]
missing_receiver[missing_key] = missing_rhs
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing_rhs")) 2
  [flatListCell 0 [1]] [("a", flatListCell 0 [1])] ["late"] true noSpace
""", {"a": [1]}, (NameError, "name 'missing_rhs' is not defined"), ("late",))
    yield Case("list binding reads elements in order", """\
x = [1]
x = [first, second]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "first")) 2
  [flatListCell 0 [1]] [("x", flatListCell 0 [1])] ["late"] true noSpace
""", {"x": [1]}, (NameError, "name 'first' is not defined"), ("late",))
    yield Case("method receiver lookup precedes argument", """\
missing_receiver.extend(missing_arg)
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing_receiver")) 1
  [] [] ["late"] true noSpace
""", {}, (NameError, "name 'missing_receiver' is not defined"), ("late",))


def audit(case, helpers):
    uses_helper = case.label in ("unchanged simple append pin", "unchanged simple extend pin")
    supplemented = case.label == "unchanged extend pin" or uses_helper
    placements = ("builtin", "preamble") if supplemented else ("stock",)
    for placement in placements:
        stock = vars(builtins).copy()
        namespace = {"__builtins__": stock}
        if case.label == "unchanged extend pin" and placement == "preamble":
            namespace["TypeError"] = stock.pop("TypeError")
        if uses_helper:
            (namespace if placement == "preamble" else stock).update(helpers)
        observed = None
        try:
            exec(compile(case.source, case.label, "exec"), namespace)
        except Exception as error:
            observed = type(error), str(error)
        assert observed == case.error, (case.label, placement, observed, case.error)
        for name, expected in case.bindings.items():
            value = namespace[name]
            assert type(value) is type(expected) and value == expected, (case.label, name, value)
        assert all(name not in namespace for name in case.absent), (case.label, namespace.keys())
        if case.label == "fresh bindings and aliased self-extension":
            assert namespace["a"] is not namespace["alias"]
        elif case.label == "nested references follow child mutation after rebinding":
            assert namespace["parent"][1] is namespace["alias"]
            assert namespace["alias"] is not namespace["child"]
            assert namespace["fresh"][1] is namespace["view"] and namespace["view"] is not namespace["alias"]
        elif case.label == "cycle outside the admitted operation":
            assert namespace["a"][0] is namespace["a"]
        elif case.label == "stock extend rejects scalar and retains prior write":
            assert namespace["a"] is namespace["alias"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    root = "tests/python/programs/original"
    pins = {}
    for name, digest in PINS.items():
        directory = "k-python/programs" if name.startswith("testlists") else "lambda-py/python-reference/lists"
        pins[name] = STOCK["SUITE"]["pinned_source"](args.upstream, f"{root}/{directory}/{name}", digest)
    helpers = INDEX["SUPPORT"]["helpers"](args.upstream, ("___assertEqual",))
    suite = list(cases(pins))
    for case in suite:
        audit(case, helpers)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            fixture, fixture.with_suffix(".lean"), [(case.source, case.lean) for case in suite], LEAN,
            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS,
                      "supplements": {"testlists9.py": ["TypeError"], "simple-append.py": ["___assertEqual"],
                                      "simple-extend.py": ["___assertEqual"]},
                      "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()
