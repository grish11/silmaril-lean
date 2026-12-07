#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check own setter publication, without treating it as setter dispatch."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-linked-descriptor.py')))
GETTER = runpy.run_path(str(Path(__file__).with_name('check-python-getter-publication.py')))
DOC = BASE['DOC']
PINS = {name: digest for name, digest in GETTER['PINS'].items() if name.endswith('testsetattr4.py')}

LEAN = BASE['LEAN'].replace('private def observeData', '''private def methods {source : Source.Module}
    (compiled : Compiled source) (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["A", "saved"].filterMap fun name => do
    let .linkedClass cls ← get name | none
    let live ← heap.liveClassDefinition cls
    let (_, fn) ← live.method
    let block ← compiled.linked[fn.code.key]?
    let body ← (Core.Closure.Dispatch.resolve compiled.table fn.code).toOption
    let checkedBody := match body.body with
      | .tryExcept ⟨[.assertConjunction tests (.assertionTuple items)], [], []⟩
          (.mutate (.storeAttribute _ "y" _) (.ret (.literal .none))) =>
        tests.length == 3 && items.length == 3
      | _ => false
    return (name, Json.mkObj [("code", toJson fn.code.key), ("path", toJson block.path),
      ("arity", toJson body.parameters.slots.length), ("captures", toJson fn.captures.toList.length),
      ("body", toJson checkedBody), ("lookup", toJson (decide
        (Core.Closure.Class.lookupMethod heap live "__set__" = .ok (some fn))))]))
private def setterGuards (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  match get "b" with
  | some v@(.linkedInstance _) =>
    let ordinary := match Core.Closure.Class.storeAttribute heap v "x" (.int 5) with
      | .error .unsupportedClass => true
      | _ => false
    let linked := match LinkedDescriptor.select heap v "x" with
      | .error .unsupportedClass => true
      | _ => false
    toJson (ordinary, linked)
  | _ => Json.null
private def observeData''').replace('      ("suites", suiteViews reached.heap', '''      ("methods", methods compiled reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("setterGuards", setterGuards reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("suites", suiteViews reached.heap''')

SETTER = ('class A:\n def __set__(self, instance, value):\n'
          '  assert self.__class__ is A and instance is b and value == 5, (self, instance, value)\n'
          '  instance.y = 6\n')
HOLDER = 'class B: x = A()\nb = B()\n'
RETURN = 'def d(instance): return instance\n'
CONTROLS = {
    'alias': SETTER + 'saved = A\n',
    'distinct-sites': SETTER + 'saved = A\n' + SETTER,
    'no-eager-body': 'x = 0\n' + SETTER.replace('  assert', '  global x\n  x += 1\n  assert'),
    'arity-cutoff': 'class A:\n def __set__(self, instance): pass\n',
    'default-cutoff': 'class A:\n def __set__(self, instance, value=5): pass\n',
    'keyword-only-cutoff': 'class A:\n def __set__(self, instance, *, value): pass\n',
    'derived-cutoff': 'class D: pass\n' + SETTER.replace('class A:', 'class A(D):'),
    'capture-cutoff': 'class A:\n def __set__(self, instance, value): return __class__\n',
    'unchecked-body-cutoff': 'class A:\n def __set__(self, instance, value): assert self is instance, (self, value)\n',
    'real-returned-store': SETTER + HOLDER + RETURN + 'd(b).x = 5\n',
    'own-shadow-store': SETTER + HOLDER + "def d(instance):\n instance.__dict__ = {'x': 7}\n return instance\n"
                        'd(b).x = 5\n',
    'different-field-store': SETTER + HOLDER + RETURN + 'd(b).z = 8\n',
    'linked-nondata-store': SETTER + HOLDER + 'x = 0\ndef c():\n global x\n x += 1\n return 7\n'
                            'b.x.z = c()\n',
}


def inspect(env):
    a, saved = env.get('A'), env.get('saved')
    def setter(cls):
        return vars(cls).get('__set__') if type(cls) is type else None
    fn = setter(a)
    b = env.get('b')
    return {'method': None if fn is None else {'arity': fn.__code__.co_argcount,
                                               'captures': list(fn.__code__.co_freevars)},
            'same_method': None if saved is None else setter(saved) is fn,
            'holder_alias': None if b is None else type(b) is env['B'],
            'holder_slot_type': None if type(env.get('B')) is not type else type(vars(env['B'])['x']) is a}


def check_publication(key, row, actual, method_body=True):
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    assert row['globals']['A'] == ordinary['globals']['A'], (key, row)
    if actual['fault']:
        assert actual['fault']['text'] == '__build_class__ not found', (key, actual)
        assert all('missingBuildClass' in s for s in completions), (key, row)
        assert not row['methods'] and not row['receipts'] and not ordinary['entries'] and not ordinary['resumes'], (key, row)
        assert all(row['globals'][name] is None for name in ('A', 'B', 'saved', 'b')), (key, row)
        return
    assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    assert not ordinary['entries'] and not ordinary['resumes'], (key, row)
    assert [name for name, _ in row['receipts']] == (['B'] if actual['holder_alias'] else []), (key, row)
    assert not any(e['name'] == '__set__' for e in actual['events']), (key, actual)
    for name, method in row['methods'].items():
        published = row['globals'][name]
        assert published['live'] and published['method'] == ['__set__', [method['code'], 0]], (key, row)
        assert method['lookup'] and method['arity'] == 3 and method['captures'] == 0, (key, row)
    if actual['method'] is not None:
        assert actual['method'] == {'arity': 3, 'captures': []} and 'A' in row['methods'], (key, actual, row)
        assert row['methods']['A']['body'] == method_body, (key, row)
    else:
        assert not row['methods'], (key, row)
    if actual['same_method'] is not None:
        assert (row['methods']['A'] == row['methods']['saved']) == actual['same_method'], (key, row)
        assert (row['globals']['A']['class'] == row['globals']['saved']['class']) == actual['same_method'], (key, row)
    if actual['holder_slot_type']:
        live = row['suites']['B']
        x = dict(live['fields'])['x']
        assert x['class'] == row['globals']['A']['class'] and x['fields'] == [], (key, row)
        assert row['suites'] == row['ordinarySuites'] == row['finiteSuites'], (key, row)
        if actual['holder_alias']:
            b = row['globals']['b']
            assert b['class'] == live['identity'] and b['instance'] != x['identity'], (key, row)
            assert not row['heap'][b['dict']] and row['setterGuards'] == [True, True], (key, row)


def check_guard_control(key, label, row, actual):
    state = row['ordinary']
    assert state == row['finite'] and row['setterGuards'] == [True, True], (key, row)
    assert row['methods']['A']['body'] and actual['fault'] is None, (key, row, actual)
    other = label == 'different-field-store'
    nested = label == 'linked-nondata-store'
    shadow = label == 'own-shadow-store'
    callee = 'c' if nested else 'd'
    g = state['globals']
    b = g['b']
    assert state['entries'] == [g[callee]['code']] and len(state['resumes']) == 1, (key, row)
    receipts = row['receipts']
    assert [name for name, _ in receipts] == ['B', callee] and all('Except.ok' in v for _, v in receipts), (key, row)
    expected = [['z', 8]] if other else [['x', 7]] if shadow else []
    assert state['heap'][b['dict']] == row['heap'][row['globals']['b']['dict']] == expected, (key, row)
    assert dict(row['suites']['B']['fields'])['x']['fields'] == [], (key, row)
    calls = [e for e in actual['events'] if e['event'] == 'call']
    assert [e['name'] for e in calls] == ['A', 'B', callee] + ([] if nested or other else ['__set__']), (key, actual)
    if nested:
        assert g['x'] == row['globals']['x'] == actual['counter'] == 1 and state['resumes'] == [7], (key, row)
        assert actual['descriptor_fields'] == {'z': 7} and actual['instance_fields'] == {}, (key, actual)
    else:
        handle = f'identity := {{ address := {b["instance"]} }}'
        assert handle in state['resumes'][0] and handle in receipts[1][1], (key, row)
        if other:
            assert actual['instance_fields'] == {'z': 8}, (key, actual)
        else:
            assert calls[-1]['descriptor'] and calls[-1]['instance'] and calls[-1]['supplied'] == 5, (key, actual)
            assert actual['instance_fields'] == ({'x': 7, 'y': 6} if shadow else {'y': 6}), (key, actual)
    if other:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    else:
        assert 'Fault.unsupportedClass' in state['completion'] and row['seeded'].endswith('.unsupported)'), (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    prefixes, sources, incomplete = {}, {}, []
    for pin, digest in PINS.items():
        raw = (args.corpus / 'tests/python/programs' / pin).read_bytes()
        assert sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            label, prefix = f'{pin}:{n}', b''.join(lines[:n])
            prefixes[label] = sha256(prefix).hexdigest()
            try:
                compile(prefix, label, 'exec', dont_inherit=True)
            except IndentationError:
                incomplete.append(label)
            else:
                sources[label] = prefix.decode()
    if not args.baseline:
        sources.update(CONTROLS)
    DOC['model'].__globals__['LEAN'] = LEAN
    rows = DOC['model'](sources)
    oracle = {f'{name}/{mask}': GETTER['oracle'](src, f'{name}/{mask}', env, inspect)
              for name, src in sources.items() for mask, env in recipes.items()}
    assert rows.keys() == oracle.keys()
    args.output.write_text(json.dumps({'rows': rows, 'cpython': oracle, 'prefixes': prefixes,
                                       'incomplete': incomplete}, indent=2) + '\n')
    for key, row in rows.items():
        label, mask = key.rsplit('/', 1)
        actual = oracle[key]
        if label in CONTROLS:
            if label.endswith('-cutoff'):
                assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
            elif label in ('alias', 'distinct-sites', 'no-eager-body') or not mask.startswith('stock'):
                check_publication(key, row, actual, label != 'no-eager-body')
                assert row['globals']['x'] == actual['counter'], (key, row)
            else:
                check_guard_control(key, label, row, actual)
            continue
        pin, n = label.rsplit(':', 1)
        first, store = (4, 10) if pin.startswith('modified/') else (2, 8)
        if int(n) >= store:
            GETTER['verify_full_oracle'](pin, actual, mask.startswith('stock'))
        if args.baseline and int(n) >= first:
            assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
        elif int(n) >= store:
            assert row == {'compiler': ('Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.CompileError.source\n'
                                       '  (Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Error.scalar\n'
                                       '    (Silmaril.Languages.Python.Compile.ModuleEntry.Error.statementProfile))')}, (key, row)
        else:
            check_publication(key, row, actual)
            if int(n) >= first:
                if mask.startswith('stock'):
                    assert row['methods']['A']['path'] == [0, 0], (key, row)
                else:
                    assert actual['deliveries'] == [first - 1], (key, actual)
    print(f'{len(prefixes)} physical prefixes, {len(incomplete)} incomplete; '
          f'{(0 if args.baseline else len(CONTROLS)) * len(recipes)} controls')


if __name__ == '__main__':
    main()
