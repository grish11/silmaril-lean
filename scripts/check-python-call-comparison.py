# SPDX-License-Identifier: MIT
"""Check a named nullary call on the left of a function-body assertion."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys
import types

PIN = 'original/k-python/programs/testfunctions8.py'
PREFIXES = {
    1: '245138a9a875ff94288fffaf8e3d5364e610be2d2606019f7b3c7e897d75dd2e',
    6: '6dd5c7f8e6c686e35ff6dd9f38a53d6eefe3e3ad9da20dd5b6b37c5398a7276a',
    7: 'c011c390ed18bb417fbf9262763977243f3fbac1ce623314aa29ea6fa6ac7e9b',
    8: '2291914a2f0c4f8a8a28151fe16b117b3d1bb54264c696dccdc5e0bd537468f6',
    9: '750b8ea48104a011c6deded2d29d1d3421f868dd77981588c071375ade5bf862',
    10: '2131896658f1580d98c35f0a74c052baacaee285cbb1080e4186511c427837c6',
    11: 'b2afc8e04acbf8e23975fba209d49855768ee74d680b3e6a79723e95303b3ad3',
    12: 'af71d2be68c19305fb779474a7e42f63d04690877a4fbe494937cafcd1614a69',
}
NAMES = ('x', 'h', 'c', 'marker', 'after')
LEAN = r'''
open Core.Closure (Heap Value)

private def describe (value : Value) : Json :=
  match value with
  | .function _ => toJson ("function" : String)
  | .int n => toJson n
  | .bool b => toJson b
  | _ => toJson ("outside observations" : String)

private def bindings (lookup : String → Option Value) : Json :=
  Json.mkObj (["x", "h", "c", "marker", "after"].map fun name =>
    (name, (lookup name).elim Json.null describe))

private def reachedHeap (heap : Heap) : Json :=
  toJson ((List.range heap.next).map fun address =>
    match heap.lookup ⟨address⟩ with
    | some (some (.closureTupleData cells)) => Json.mkObj [("tuple", toJson (cells.map Core.Closure.CellId.address))]
    | some (some payload) => describe payload
    | some none => toJson ("empty" : String)
    | none => toJson ("missing" : String))

private def ordinary {source : Source.Module} (compiled : Compiled source) : IO Json := do
  let (_, state) := runPrefix compiled.table 4096 (.ready (Seeded.callbackSession .empty .empty) compiled.instructions)
  let .finished reached completed := state | throw (IO.userError "ordinary prefix exhausted")
  let error := match completed with
    | .normal => Json.null
    | .raised error => runtimeView error
    | .assertionError => errorView (.empty .assertionError)
    | fault => toJson (reprStr fault)
  return Json.mkObj [("bindings", bindings reached.globals), ("error", error), ("heap", reachedHeap reached.heap)]

private def observe (label : String) (source : Source.Module) : IO Unit := do
  let data : Json ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let ran ← ordinary compiled
      let seeded := Seeded.run .empty compiled
      pure (Json.mkObj [("ordinary", ran), ("seeded", toJson (reprStr seeded.completion)),
        ("seeded_bindings", bindings (fun name => (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?)),
        ("seeded_heap", reachedHeap seeded.heap), ("seeded_calls", toJson (seeded.calls.map fun call => (call.callee, call.observation.result.isOk)))])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", data)]).compress)
'''


def stock(source):
    env = {}
    try:
        exec(compile(source, '<call equality>', 'exec', optimize=0), env)
    except (NameError, TypeError, AssertionError, UnboundLocalError) as error:
        result = [type(error).__name__, str(error)]
    else:
        result = None
    return dict(error=result, bindings={k: 'function' if isinstance(env.get(k), types.FunctionType) else env.get(k)
                                        for k in NAMES})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in PREFIXES}
    assert raw == prefixes[12]
    assert {n: hashlib.sha256(data).hexdigest() for n, data in prefixes.items()} == PREFIXES
    cases = {f'pin_{n}': p.decode('ascii') for n, p in prefixes.items()}
    effects = ('marker = 0\nc = 17\ndef h():\n y = 2\n def b():\n  global marker\n'
               '  marker = marker + 1\n  return %s\n assert b() == 2\n return b\nc = h()\nafter = 9\n')
    cases.update({
        'capture_and_one_call': effects % 'y',
        'reached_write_before_assertion': (effects % 'y').replace('b() == 2', 'b() == False'),
        'callee_error_before_comparison': effects % 'y + missing',
        'boolean_int_equality': 'def h():\n def b(): return 0\n assert b() == False\n return b\nc = h()\n',
        'global_callable_rebind': 'def b(): return 1\ndef a(): return 0\ndef h():\n assert b() == False\n'
                                 ' return 7\nb = a\nc = h()\n',
        'saved_local_alias': 'def h():\n def b(): return 0\n f = b\n b = 7\n assert f() == False\n return f\nc = h()\n',
        'rebound_noncallable': 'def h():\n def b(): return 0\n b = 7\n assert b() == False\nc = 17\nc = h()\nafter = 9\n',
        'missing_global_callee': 'def h():\n assert missing() == False\nc = 17\nc = h()\nafter = 9\n',
        'refuse_message': 'def h():\n def b(): return 0\n assert b() == False, "message"\nh()\n',
        'refuse_formal_callee': 'def h(seed): assert seed() == 5\n',
        'refuse_nonnullary': 'def h():\n def b(x): return x\n assert b(0) == False\nh()\n',
        'refuse_right_call': 'def h():\n def b(): return 0\n assert False == b()\nh()\n',
        'refuse_non_numeric_literal': 'def h():\n def b(): return 0\n assert b() == "text"\nh()\n',
        'refuse_chain': 'def h():\n def b(): return 0\n assert b() == False == 0\nh()\n',
        'refuse_dynamic_comparison': 'def a(): return 0\ndef h():\n def b(): return a\n assert b() == 2\nh()\n',
    })
    repo = Path(__file__).resolve().parents[1]
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    snippets = []
    for i, (label, source) in enumerate(cases.items()):
        _, marker, code = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval observe "{label}" src{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN, snippets)
    assert rows.keys() == cases.keys()
    reference = {label: stock(source) for label, source in cases.items()}
    for label, row in rows.items():
        expected = reference[label]
        if label.startswith('refuse_') and label != 'refuse_dynamic_comparison':
            reason = 'bodyShape' if label == 'refuse_message' else 'expressionShape'
            assert row['rejected'].endswith(f'.{reason}))'), (label, row)
            continue
        result = row['ordinary']
        if label == 'refuse_dynamic_comparison':
            assert expected['error'] == ['AssertionError', '']
            assert result['error'].endswith('.unsupportedEqualityOperands)'), row
            continue
        error = expected['error']
        if label == 'rebound_noncallable':
            assert error == ['TypeError', "'int' object is not callable"]
            error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable'
        assert result['error'] == error and result['bindings'] == expected['bindings'], (label, row, expected)
        expected_heap = [2, {'tuple': [0]}] if label in ('capture_and_one_call', 'reached_write_before_assertion',
                                                        'callee_error_before_comparison') else []
        assert result['heap'] == expected_heap, (label, row)
        if label in ('pin_1', 'pin_6', 'pin_7', 'pin_8'):
            assert row['seeded'] == 'Except.ok ()' and row['seeded_bindings'] == expected['bindings'], row
        if label in ('pin_9', 'pin_10', 'pin_11', 'pin_12'):
            assert row['seeded'].endswith('.unsupported)'), row
            assert row['seeded_bindings'] == reference['pin_8']['bindings'], row
            assert not row['seeded_heap'] and row['seeded_calls'] == [['h', False]], row
    assert reference['pin_12']['error'] is None
    args.output.write_text(json.dumps(dict(pin=PIN, prefixes=PREFIXES, lean=rows, stock=reference), indent=2) + '\n')
    print(f'passed: {len(cases)} call-result equality, reached-effect, refusal, and exact prefix checks')


if __name__ == '__main__':
    main()
