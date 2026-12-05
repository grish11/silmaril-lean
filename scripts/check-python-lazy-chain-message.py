#!/usr/bin/env python3
"""Compare lazy returned-callee assertion messages with CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
open Core.Closure (Heap Value RuntimeError ExceptionInstance)
open Core.Closure.Executor (Event)

private def scalarArg : Core.Module.Value → Json
  | .int n => toJson ("int", toJson n)
  | .bool b => toJson ("bool", toJson b)
  | .none => toJson ("NoneType", Json.null)

private def assertionArgs (session : Core.Module.Functions.Session) (value : ExceptionInstance) : Json :=
  let args := match value with
    | .empty .assertionError => toJson ([] : List Json)
    | .assertionScalar value => toJson [scalarArg value]
    | .message .assertionError value => toJson [("str", text value)]
    | .assertionDictionary object =>
      let same := fun name => match session.globals name with
        | some (.dictionary current) => decide (current = object)
        | _ => false
      toJson [("dict", same "payload" && same "saved")]
    | _ => Json.null
  Json.mkObj [("kind", toJson ("AssertionError" : String)), ("args", args),
    ("text", toJson (value.stockStr?.map text))]

private def diagnostic (session : Core.Module.Functions.Session) : Completion → Json
  | .normal => Json.null
  | .assertionError => assertionArgs session (.empty .assertionError)
  | .raised (.raisedInstance value) =>
    if value.classify == .assertionError then assertionArgs session value else runtimeView (.raisedInstance value)
  | .raised error => runtimeView error
  | fault => toJson (reprStr fault)

private def summarize (name : String) (source : Source.Module) : IO Unit := do
  let row ← match compile source with
    | .error reason => pure (Json.mkObj [("rejected", toJson (reprStr reason))])
    | .ok compiled => do
      let (events, state) := runPrefix compiled.table 4096 (.ready (Seeded.callbackSession .empty .empty) compiled.instructions)
      let .finished session completion := state | throw (IO.userError "prefix exhausted")
      let seeded := Seeded.run .empty compiled
      let entered := events.filterMap fun
        | .enter (.function function) => some function.code.key
        | _ => none
      let conditions := Json.mkObj [("error", diagnostic session completion), ("entries", toJson entered),
        ("bindings", bindings session.globals), ("heap", reachedHeap session.heap),
        ("seeded_error", toJson (reprStr seeded.completion)), ("seeded_heap", reachedHeap seeded.heap),
        ("seeded_bindings", bindings fun name => (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?),
        ("seeded_calls", toJson (seeded.calls.map fun call => call.callee))]
      pure conditions
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson name), ("data", row)]).compress)
'''

FACTORY = '''marker = 0
def test():
 global marker
 marker = marker + 1
 needle = 6
 def result():
  global marker
  marker = marker + 2
  return needle
 return result

def why():
 global marker
 marker = marker + 4
 weight = 8
 def reason():
  global marker
  marker = marker + weight
  return payload
 return reason
'''


def stock(source):
    scope, calls = {}, []

    def observe(frame, event, _):
        if event == 'call' and frame.f_code.co_filename == '<peer>':
            calls.append(frame.f_code.co_name)

    sys.setprofile(observe)
    try:
        exec(compile(source, '<peer>', 'exec'), scope)
        error = None
    except AssertionError as exc:
        args = []
        for value in exc.args:
            kind = type(value).__name__
            if kind == 'dict':
                args.append([kind, value is scope['payload'] is scope['saved']])
            elif kind == 'function':
                args.append([kind, value is scope['test']])
            else:
                args.append([kind, value])
        if 'payload' in scope and exc.args:
            assert exc.args[0] is scope['payload']
        error = dict(kind='AssertionError', args=args,
                     text=None if args and args[0][0] in ('dict', 'function') else str(exc))
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    finally:
        sys.setprofile(None)
    return dict(error=error, calls=calls[1:], bindings={name: scope.get(name) for name in ('x', 'marker', 'after')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5), sys.version
    repo = Path(__file__).resolve().parents[1]
    peer = runpy.run_path(str(repo / 'scripts/check-python-chained-assertion.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-call-comparison.py'))['LEAN']
    diagnostics = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    pin = (args.corpus / peer['PIN']).read_bytes()
    assert hashlib.sha256(pin).hexdigest() == peer['PREFIXES'][8]
    cases = {}
    for line, digest in peer['PREFIXES'].items():
        prefix = b''.join(pin.splitlines(keepends=True)[:line])
        assert hashlib.sha256(prefix).hexdigest() == digest, line
        cases[f'pin_{line}'] = prefix.decode()
    prefix = cases['pin_7']
    false = 'assert test()() == 7, why()()\nafter = 9\n'
    true = 'assert test()() == 6, why()()\nafter = 9\n'
    cases.update({
        'pin_false_control': cases['pin_8'].replace('== 6', '== 7'),
        'skip_missing': FACTORY + true.replace('why()', 'missing()'),
        'skip_live_message': FACTORY + 'payload = 25\n' + true,
        'false_missing_message': FACTORY + false.replace('why()', 'missing()'),
        'false_bad_factory': FACTORY + 'why = 7\n' + false,
        'false_noncallable_result': FACTORY.replace('return reason', 'return 7') + false,
        'false_missing_result_read': FACTORY + false,
        'false_factory_error': FACTORY.replace('return reason', 'return absent') + false,
        'condition_factory_error': FACTORY.replace('return result', 'return absent') + false,
        'condition_result_error': FACTORY.replace('return needle', 'return absent') + false,
        'condition_compare_fault': FACTORY.replace('return needle', 'return test') + 'payload = False\n' + false,
        'message_result_fault': ('def relay(value): return value\nf = relay(3 / 2)\n' +
                                 FACTORY.replace('return payload', 'return weight + f') + false),
        'unsupported_payload': FACTORY.replace('return payload', 'return test') + false,
        'no_argument': FACTORY + 'assert test()() == 7\nafter = 9\n',
        'literal_call_message_refused': FACTORY + 'assert test()() == 6, why()\n',
        'literal_text_message_refused': FACTORY + 'assert test()() == 6, "unused"\n',
        'nonliteral_rhs_refused': FACTORY + 'assert test()() == marker, why()()\n',
        'message_args_refused': FACTORY + 'assert test()() == 6, why()(0)\n',
        'protected_refused': FACTORY + 'try:\n assert test()() == 6, why()()\nexcept TypeError:\n pass\n',
    })
    for name, value in [('integer', '88888888'), ('bool', 'False'), ('none', 'None'), ('text', '"actual"'),
                        ('dict', '{"retained": 9}')]:
        cases[f'payload_{name}'] = FACTORY + f'payload = {value}\nsaved = payload\n' + false
    cases['live_message_factory'] = (
        'def wrong(): return 7\nwhy = wrong\n' + FACTORY.replace('def why():', 'def actual():').replace(
            'global marker\n  marker = marker + 2', 'global marker, why\n  marker = marker + 2\n  why = actual').replace(
            'global marker\n marker = marker + 4', 'global marker, why\n marker = marker + 4\n why = wrong') +
        'payload = 25\n' + false
    )
    snippets = []
    for i, (name, source) in enumerate(cases.items()):
        _, fence, block = emitter(ast.parse(source), source).partition('public def pythonSource')
        assert fence
        snippets.append(f'section\nopen Source\nprivate def source{i}' +
                        block.replace(' : Module ', ' : Source.Module ', 1) + f'\n#eval summarize "{name}" source{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + LEAN, snippets)
    assert rows.keys() == cases.keys()
    rejected = {name for name in cases if name.endswith('_refused')}
    refs = {name: stock(source) for name, source in cases.items() if name not in rejected}
    for name, row in rows.items():
        if name in rejected:
            assert 'rejected' in row, (name, row)
            continue
        assert 'rejected' not in row, (name, row)
        if name == 'unsupported_payload':
            assert refs[name]['error'] == dict(kind='AssertionError', args=[['function', True]], text=None)
            assert row['error'].endswith('.unsupportedAssertionMessage)'), row
            assert row['bindings']['marker'] == 15 and row['bindings']['after'] is None
        else:
            expected = refs[name]
            error = expected['error']
            if name in ('false_bad_factory', 'false_noncallable_result'):
                assert error == ['TypeError', "'int' object is not callable"]
                error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable'
            elif name in ('condition_compare_fault', 'message_result_fault'):
                fault = 'unsupportedEqualityOperands' if name.startswith('condition') else 'unsupportedFloatOperand'
                assert row['error'].endswith(f'.{fault})'), row
                if name.startswith('condition'):
                    assert row['bindings']['marker'] == 3 and row['bindings']['after'] is None
            else:
                assert len(row['entries']) == len(expected['calls']), (name, row, expected)
            if name not in ('condition_compare_fault', 'message_result_fault'):
                assert row['error'] == error, (name, row, expected)
            if name != 'condition_compare_fault':
                for key, value in expected['bindings'].items():
                    assert row['bindings'][key] == value, (name, key, row, expected)
        if name in ('pin_1', 'pin_5', 'pin_6', 'pin_7'):
            assert row['seeded_error'] == 'Except.ok ()'
        else:
            assert row['seeded_error'].endswith('.unsupported)'), (name, row)
            assert row['seeded_calls'] == (['relay'] if name == 'message_result_fault' else []), (name, row)
            assert row['seeded_bindings']['marker'] == (0 if 'marker = 0' in cases[name] else None)
            assert row['seeded_bindings']['after'] is None
    true_entries = rows['pin_8']['entries']
    assert len(true_entries) == 2 and true_entries[0] != true_entries[1]
    assert rows['pin_false_control']['entries'] == true_entries * 2
    assert rows['pin_8']['heap'] == [6, {'tuple': [0]}]
    assert rows['pin_false_control']['heap'] == [6, {'tuple': [0]}, 6, {'tuple': [2]}]
    assert rows['payload_none']['error']['args'] == [['NoneType', None]] and rows['no_argument']['error']['args'] == []
    assert rows['payload_dict']['error']['args'] == [['dict', True]]
    assert rows['payload_integer']['heap'] == rows['live_message_factory']['heap'] == [6, {'tuple': [0]}, 8, {'tuple': [2]}]
    assert rows['false_missing_result_read']['heap'] == rows['payload_integer']['heap']
    assert rows['message_result_fault']['heap'] == rows['payload_integer']['heap']
    args.output.write_text(json.dumps(dict(pin=peer['PIN'], prefixes=peer['PREFIXES'], lean=rows, cpython=refs), indent=2) + '\n')
    print(f'passed: {len(cases)} lazy chained message differentials, refusals and exact prefixes')


if __name__ == '__main__':
    main()
