#!/usr/bin/env python3
"""Check the sole local *rest formal and ordered positional collection against CPython."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys

SHA = '46ffb1ae3bcd58b53251700d16e72a2f4b36afa0c84be5ce569909918ffcefae'
NAMES = ('destination', 'second', 'shared', 'marker', 'entered')
LEAN = r'''
private def restValue (heap : Heap) (value : Value) : Json :=
  let element : Core.Module.TupleDispatch.Element → Json
    | .scalar (.int n) => toJson n
    | .scalar (.bool b) => toJson b
    | .scalar .none => Json.null
    | .text _ => toJson "unexpected text"
  match value with
  | .int n => toJson n
  | .bool b => toJson b
  | .none => Json.null
  | other => match heap.flatTupleContents? other with
    | some items => Json.mkObj [("tuple", toJson (items.map element))]
    | none => toJson "unrepresented"

private def restIdentity : Value → Value → Option Bool
  | .tuple [], .tuple [] => some true
  | .tupleObject a, .tupleObject b => some (a.address == b.address)
  | _, _ => none

private def restCheck (label : String) (source : Source.Module) : IO Unit := do
  let view ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let stock := Seeded.linkedClassSeed ⟨[], [("object", .stockObjectClass),
        ("int", .builtin .int), ("float", .builtin .float)]⟩ (Core.Text.ofString "__main__")
      let (_, state) := Run.runPrefix compiled.table 4096
        (.ready (Seeded.callbackSession stock .empty) compiled.instructions)
      let .finished reached completion := state | throw (IO.userError (label ++ ": prefix did not settle"))
      let error := match completion with
        | .normal => Json.null
        | .raised value => runtimeView value
        | .assertionError => errorView (.empty .assertionError)
        | .executorFault .unsupportedTupleElement => toJson "tuple domain refusal"
        | .executorFault .unsupportedPreparedCall => toJson "argument bound refusal"
        | other => toJson (reprStr other)
      let identity := fun name => do
        let first ← reached.globals "destination"
        let other ← reached.globals name
        restIdentity first other
      pure (Json.mkObj [("cells", toJson reached.heap.next), ("error", error),
        ("bindings", Json.mkObj (["destination", "second", "shared", "marker", "entered"].map fun name =>
          (name, (reached.globals name).elim Json.null (restValue reached.heap)))),
        ("same_second", toJson (identity "second")), ("same_shared", toJson (identity "shared"))])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", view)]).compress)
'''


def observe(source):
    scope = {'__name__': '__main__', '__builtins__': dict(vars(builtins))}
    error = None
    try:
        exec(compile(source, '<rest collector>', 'exec'), scope)
    except (AssertionError, NameError, TypeError) as exc:
        error = [type(exc).__name__, str(exc)]
    def view(value):
        if type(value) is tuple:
            return {'tuple': [view(item) for item in value]}
        if type(value) is type:
            return {'class': value.__name__}
        return value
    first = scope.get('destination')
    return dict(error=error, bindings={name: view(scope.get(name)) for name in NAMES},
                same_second=(first is scope['second']) if type(first) is tuple and 'second' in scope else None,
                same_shared=(first is scope['shared']) if type(first) is tuple and 'shared' in scope else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses5.py').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA
    source = raw.decode('ascii')
    helper = ast.parse(source).body[0]
    assert isinstance(helper, ast.FunctionDef) and helper.end_lineno == 5
    assert observe(source)['error'] is None
    prefix = ''.join(source.splitlines(keepends=True)[:helper.end_lineno])
    rest = '''def collect(*items):
 global entered
 entered = 8
 return items
'''
    effects = '''def effect():
 global marker
 marker = 7
 return 5
'''
    select = '''def switch():
 global collect, marker
 collect = 0
 marker = 7
 return 5
'''
    cases = {
        'whole_pin': (source, 'protectedClassBaseProfile'),
        'unchanged_helper_prefix': (prefix, 'protectedClassBaseProfile'),
        'local_class_in_try_without_star': (prefix.replace('class A(* t)', 'class A'), 0),
        'starred_local_base_without_try': ('def helper(*t):\n class A(*t): pass\n', 'bodyShape'),
        'fresh_ordered_and_alias': (rest.replace(' return items', ' assert items == (4, True, None, 2)\n return items') +
            'alias = collect\ncollect = 0\nempty = None\ndestination = alias(4, True, empty, 2)\n'
            'second = alias(4, True, empty, 2)\nshared = destination\n', 2),
        'canonical_empty': (rest + 'destination = collect()\nsecond = collect()\nshared = destination\n', 0),
        'resolve_before_argument_rebinds': (rest + select + 'destination = collect(switch(), 9)\n', 1),
        'missing_callee_skips_arguments': (rest + effects + 'destination = 9\ndestination = absent(effect())\n', 0),
        'later_argument_error_keeps_effects': (rest + effects + 'destination = 9\ndestination = collect(effect(), missing)\n', 0),
        'body_failure_keeps_tuple_and_effects': (rest.replace(' return items', ' assert False') +
            'destination = 9\ndestination = collect(5)\n', 1),
        'class_arguments_outside_tuple_domain': (rest + 'destination = 9\ndestination = collect(int, float)\n', 'tuple domain refusal'),
        'item_refusal_after_argument_effects': (rest + effects + 'destination = 9\ndestination = collect(effect(), object)\n', 'tuple domain refusal'),
        'argument_bound': (rest + 'destination = 9\ndestination = collect(' + ', '.join(['1'] * 17) + ')\n', 'argument bound refusal'),
        'fixed_prefix_refused': ('def f(x, /, *items):\n return items\n', 'parameterProfile'),
        'keyword_only_refused': ('def f(*items, key=1):\n return items\n', 'parameterProfile'),
        'keyword_collector_refused': ('def f(*items, **keys):\n return items\n', 'parameterProfile'),
        'annotation_refused': ('def f(*items: int):\n return items\n', 'parameterProfile'),
        'captured_collector_refused': ('def f(*items):\n def g(): return items\n return g\n', 'parameterProfile'),
        'keyword_call_refused': (rest + 'collect(key=1)\n', 'reject'),
        'starred_call_refused': (rest + 'collect(*(1, 2))\n', 'reject'),
    }
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    expected, stock, snippets = {}, {}, []
    for index, (label, (text, profile)) in enumerate(cases.items()):
        stock[label] = observe(text)
        if isinstance(profile, int):
            expected[label] = dict(stock[label], cells=profile)
        elif profile.endswith(' refusal'):
            assert stock[label]['error'] is None and stock[label]['bindings']['entered'] == 8
            expected[label] = dict(stock[label], error=profile, cells=0)
            expected[label]['bindings'] = dict(stock[label]['bindings'], destination=9, entered=None)
        else:
            expected[label] = profile
        _, marker, tail = emitter['emit'](ast.parse(text), text).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def rest_{index}' +
                        tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval restCheck "{label}" rest_{index}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN, snippets)
    assert rows.keys() == expected.keys()
    for label, row in rows.items():
        wanted = expected[label]
        if isinstance(wanted, str):
            assert 'rejected' in row and (wanted == 'reject' or wanted in row['rejected']), (label, row, wanted)
        else:
            assert row == wanted, (label, row, wanted)
    args.output.write_text(json.dumps({'stock': stock, 'lean': rows, 'pin_sha256': SHA,
        'prefix_sha256': hashlib.sha256(prefix.encode('ascii')).hexdigest()}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} positional collector, identity, effect, cutoff and refusal comparisons')


if __name__ == '__main__':
    main()
