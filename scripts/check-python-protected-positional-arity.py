#!/usr/bin/env python3
"""Check the failure-only Seeded protected positional bridge against CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]

    def script(name):
        return runpy.run_path(str(repo / 'scripts' / name))

    peer = script('check-python-starred-list-assertion.py')
    hashes = {**peer['HASHES'],
              12: '00390282c2ac025716d7521c7facd66d68515c653785b1038266bc97f589d11b',
              18: '9c6d45db71557e06d48f202c4337553361789da1be7c91e52d90b785c9492678'}
    raw = (args.corpus / peer['PIN']).read_bytes()
    fragments = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in hashes}
    assert raw == fragments[19]
    assert {n: hashlib.sha256(fragment).hexdigest() for n, fragment in fragments.items()} == hashes
    call = ast.parse(raw).body[-2].body[0].value
    assert ast.dump(call) == ('Call(func=Name(id=\'a\', ctx=Load()), '
                             'args=[Constant(value=1), Constant(value=2), Constant(value=3)])')
    cases = {f'pin_{n}_{mode}': (fragment.decode(), mode)
             for n, fragment in fragments.items() for mode in ('stock', 'empty')}
    base = 'marker=0\ndef f(a,b):\n global marker\n marker=99\n'
    suite = 'try:\n marker=7\n f(1,2,3)\n after=9\nexcept TypeError:\n x=marker\n'
    cases.update({name: (source, 'stock') for name, source in {
        'excess': base + suite,
        'missing_formal': base + suite.replace('1,2,3', '1'),
        'empty_actuals': base + suite.replace('1,2,3', ''),
        'live_operands': base + 'actual=50\n' + suite.replace(' marker=7', ' actual=3\n marker=7').replace('1,2,3', '1,2,actual'),
        'alias_reraise': (base + 'old=f\ndef f(a): pass\n' + suite.replace(' f(', ' old(').replace(' x=marker', ' raise')),
        'live_replacement': base + 'def f(a): pass\n' + suite.replace(' x=marker', ' raise'),
        'missing_filter': base + suite.replace('except TypeError:', 'except Absent:'),
        'invalid_filter': base + suite.replace(' marker=7', ' TypeError=8\n marker=7'),
        'nonmatching_filter': base + suite.replace(' marker=7', ' TypeError=ValueError\n marker=7'),
        'first_matching': base + suite.replace('except TypeError:', 'except NameError:\n x=10\nexcept Exception:'),
        'missing_callee_first': base + suite.replace('f(1,2,3)', 'absent(first_missing, second_missing, 3)'),
        'missing_operand_first': base + suite.replace('1,2,3', 'first_missing,second_missing,3'),
        'missing_operand_before_noncallability': base + 'f=8\n' + suite.replace('1,2,3', 'first_missing,2,3'),
        'refuse_bound_payload': base + suite.replace('except TypeError:', 'except TypeError as err:'),
        'refuse_collectors': 'marker=0\ndef f(*args): return args\n' + suite,
        'refuse_defaults': 'marker=0\ndef f(a,b=2): pass\n' + suite,
        'refuse_matching_arity': base + suite.replace('1,2,3', '1,2'),
        'refuse_large_actuals': base + suite.replace('1,2,3', '1,2,3,4'),
        'refuse_large_signature': 'marker=0\ndef f(a,b,c,d): pass\n' + suite,
        'refuse_nullary_signature': 'marker=0\ndef f(): pass\n' + suite,
        'refuse_noninteger_actual': base + 'last=False\n' + suite.replace('1,2,3', '1,2,last'),
        'refuse_outside_try': base + 'f(1,2,3)\n',
        'refuse_handler_body': base + 'try:\n raise TypeError\nexcept TypeError:\n f(1,2,3)\n',
        'refuse_destination_binding': base + suite.replace(' f(1,2,3)', ' seen=f(1,2,3)'),
        'refuse_nested_arguments': base + 'def g():\n global marker\n marker=8\n return 1\n' + suite.replace('1,2,3', 'g(),2,3'),
    }.items()})
    replay = script('replay-python-legacy.py')
    emit = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    common = script('check-python-call-comparison.py')['LEAN'].split('private def observe')[0]
    diagnostics = script('check-python-module-class.py')['LEAN']
    summary = script('check-python-lazy-chain-message.py')['LEAN']
    summary = summary.replace('(source : Source.Module) : IO Unit', '(mode : String) (source : Source.Module) : IO Unit')
    summary = summary.replace('      let (events, state)', '''      let filters := if name.startsWith "pin_" then [("TypeError", Core.Closure.ExceptionClass.typeError)] else
        [("TypeError", .typeError), ("NameError", .nameError), ("ValueError", .valueError), ("Exception", .exception)]
      let space : Core.Module.SeededCall.Namespace := if mode == "stock" then
        ⟨[], filters.map fun (name, kind) => (name, .exceptionClass kind)⟩ else .empty
      let (events, state)''').replace('Seeded.callbackSession .empty .empty', 'Seeded.callbackSession space .empty')
    summary = summary.replace('let seeded := Seeded.run .empty', 'let seeded := Seeded.run space')
    snippets = []
    for i, (label, (source, mode)) in enumerate(cases.items()):
        _, marker, code = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{label}" "{mode}" src{i}\nend\n')
    model = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summary, snippets)
    peers = {}
    for label, (source, mode) in cases.items():
        filters = (TypeError,) if label.startswith('pin_') else (TypeError, NameError, ValueError, Exception)
        env = {'__builtins__': ({kind.__name__: kind for kind in filters} if mode == 'stock' else {})}
        code = compile(source, label, 'exec', optimize=0)
        events = []

        def trace(frame, event, detail):
            if frame.f_code.co_filename == label:
                if event == 'call' and frame.f_code is not code:
                    events.append(['entry', frame.f_code.co_name, dict(frame.f_locals)])
                if event == 'exception':
                    kind, exc, _ = detail
                    events.append(['exception', frame.f_lineno, kind.__name__, str(exc)])
            return trace

        sys.settrace(trace)
        try:
            exec(code, env)
        except Exception as exc:
            error = [type(exc).__name__, str(exc)]
        else:
            error = None
        finally:
            sys.settrace(None)
        seen = {k: env.get(k) for k in ('x', 'h', 'c', 'marker', 'after', 'seen')}
        peers[label] = dict(error=error, events=events, bindings=seen)
        row = model[label]
        assert 'entries' in row, (label, row)
        refusal = label.startswith('refuse_')
        target = label == 'refuse_bound_payload'
        if target:
            assert row['error'].endswith('.Completion.scalarProfile'), (label, row)
        else:
            assert row['bindings'] == seen and len(row['entries']) == sum(event[0] == 'entry' for event in events), (label, row)
            if label in ('alias_reraise', 'live_replacement', 'nonmatching_filter', 'refuse_outside_try', 'refuse_handler_body'):
                expected = 1 if label == 'live_replacement' else 2
                assert error[0] == 'TypeError' and row['error'].endswith(f'.RuntimeError.positionalArity {expected} 3'), (label, row)
            elif label == 'invalid_filter':
                assert error[0] == 'TypeError' and row['error'].endswith('.RuntimeError.invalidHandlerClass'), (label, row)
            else:
                assert row['error'] == error, (label, row)
        if label == 'refuse_collectors':
            assert row['heap'] == ['outside observations'] and row['seeded_heap'] == [], (label, row)
        else:
            assert row['heap'] == row['seeded_heap'], (label, row)
        if refusal:
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported'), (label, row)
            assert row['seeded_bindings']['x'] is None and row['seeded_bindings']['after'] is None, (label, row)
            expected_calls = [] if target else [['g', True], ['f', False]] if label == 'refuse_nested_arguments' else [['f', False]]
            assert row['seeded_calls'] == expected_calls, (label, row)
        else:
            assert row['seeded_error'] == row['error'] and row['seeded_bindings'] == row['bindings'], (label, row)
            expected_calls = ([['a', True]] if label.startswith('pin_') and not label.startswith('pin_4_') else
                              [['absent', False]] if label == 'missing_callee_first' else
                              [['f', False]] if label.startswith('missing_operand') else [])
            assert row['seeded_calls'] == expected_calls, (label, row)
    whole = peers['pin_19_stock']
    assert whole['events'] == [['entry', 'a', {'x': 1, 'y': 2}],
                               ['exception', 8, 'TypeError', 'a() argument after * must be an iterable, not int'],
                               ['exception', 15, 'TypeError', 'a() takes 2 positional arguments but 3 were given']]
    assert model['pin_12_stock']['seeded_bindings']['x'] == 3 and model['pin_19_stock']['seeded_bindings']['x'] == 4
    assert model['refuse_nested_arguments']['seeded_bindings']['marker'] == 8
    args.output.write_text(json.dumps(dict(prefixes=hashes, lean=model, stock=peers), indent=2) + '\n')
    print(f'checked: {len(cases)} protected positional arity differential, priority and refusal controls')


if __name__ == '__main__':
    main()
