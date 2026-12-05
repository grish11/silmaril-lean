#!/usr/bin/env python3
"""Differential for a direct stock-int subclass with checked Python __new__."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
private def intNewView (heap : Heap) (lookup : String → Option Value) (error : Json) : Json :=
  let scalar name := match lookup name with | some (.int n) => toJson n | _ => Json.null
  let cls := (lookup "Alias").orElse (fun _ => lookup "A")
  let checked := match cls with
    | some (.linkedClass cls) =>
      let actual := Core.Closure.Class.Heap.liveClassDefinition heap cls
      let expected : ClassHierarchy := ⟨[.int], .int, [.int, .object]⟩
      actual.any fun (stored : Core.Closure.LinkedClass) => stored.metaclass.isNone && (stored.hierarchy == some expected) &&
        (match stored.hooks with
         | [.staticNew new, .initialize _] => new.owner == cls.identity
         | _ => false)
    | _ => false
  Json.mkObj [("shape", toJson checked), ("destination", scalar "destination"), ("marker", scalar "marker"), ("error", error)]

private def intNewCheck (label profile : String) (steps : Nat) (source : Source.Module) : IO Unit := do
  let emit (value : Json) := IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", value)]).compress)
  if profile == "compile_refusal" then
    emit (toJson (match compile source with | .error _ => true | .ok _ => false))
    return
  let compiled ← match compile source with
    | .ok compiled => pure compiled
    | .error error => throw (IO.userError s!"statement compile: {label}: {reprStr error}")
  let stock := (Seeded.linkedClassSeed ⟨[], [("int", .builtin .int), ("object", .stockObjectClass), ("type", .stockTypeClass)]⟩
    (Core.Text.ofString "fixture")).bindGlobal "destination" (.int 13)
  let (events, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession stock .empty) compiled.instructions)
  let .finished reached completion := state | throw (IO.userError s!"module did not finish: {label}")
  let ordinaryError := match completion with
    | .normal => Json.null
    | .raised value => runtimeView value
    | .assertionError => errorView (.empty .assertionError)
    | .executorFault .unsupportedClass => toJson "profile refusal"
    | other => toJson (reprStr other)
  let cls := (reached.globals "Alias").orElse (fun _ => reached.globals "A")
  if profile != "plain_class" then
    if let some (.linkedClass definition) := cls then
      let [.staticNew new, .initialize init] := definition.hooks | throw (IO.userError "wrong retained hooks")
      let newEntries := events.filter fun
        | .enter (.function fn) => fn.code.key == new.wrapped.function.code.key
        | _ => false
      unless newEntries.length == steps do throw (IO.userError s!"wrong number of allocation entries: {label}")
      unless !(events.any fun | .enter (.function fn) => fn.code.key == init.function.code.key | _ => false) do
        throw (IO.userError "foreign result entered init")
  let seeded := Seeded.run stock compiled
  let seededError := match seeded.completion with
    | .ok () => Json.null
    | .error (.raised (.runtime value)) => runtimeView value
    | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
    | .error (.directCallFault .unsupportedClass) => toJson "profile refusal"
    | .error other => toJson (reprStr other)
  let ordinary := intNewView reached.heap reached.globals ordinaryError
  let seededView := intNewView seeded.heap (fun n => (seeded.residual.lookupGlobal n).bind Seeded.ordinaryValue?) seededError
  emit (Json.mkObj [("ordinary", ordinary), ("seeded", seededView)])
'''


def oracle(source):
    env = {'__name__': 'fixture', 'destination': 13, '__builtins__': dict(vars(builtins))}
    entered = []
    def trace(frame, event, arg):
        if frame.f_globals is env and event == 'call' and frame.f_code.co_name in ('__new__', '__init__'):
            entered.append(frame.f_code.co_name)
            if frame.f_code.co_name == '__new__':
                owner = env.get('Alias', env['A'])
                assert next(iter(frame.f_locals.values())) is owner
        return trace
    failure = None
    sys.settrace(trace)
    try:
        exec(compile(source, '<pin-or-control>', 'exec'), env)
    except (AssertionError, TypeError, NameError) as exc:
        failure = [type(exc).__name__, str(exc)]
    finally:
        sys.settrace(None)
    cls = env.get('Alias', env.get('A'))
    shape = (type(cls) is type and cls.__mro__ == (cls, int, object) and cls.__base__ is int and
             type(vars(cls).get('__new__')) is staticmethod and cls.__new__ is vars(cls)['__new__'].__func__ and
             cls.__init__ is vars(cls)['__init__'])
    return dict(destination=env['destination'], marker=env.get('marker'), error=failure, shape=shape), entered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    root = args.corpus / 'tests/python/programs/original/k-python/programs'
    pins = {}
    for n, digest in [(7, '16bf1beb504c8c12b4883a9f3441b6684ad4ea69ac8501396aa1471f7893c4a2'),
                      (8, '0f0bfe5db21c9e8a12f48797a627d86ecfa959794469c1ea1612c531d82eb39b')]:
        pin = (root / f'testclasses{n}.py').read_bytes()
        assert hashlib.sha256(pin).hexdigest() == digest
        pins[n] = pin.decode('ascii')
    prefix = '''Base = int
class A(Base):
 def __new__(cls, x):
  global marker
  assert cls == Alias
  assert x == 5
  marker = 8
  return x
 def __init__(self, x): assert False
Alias = A
A = 10
'''
    plain = '''class B: pass
class A:
 def __init__(self):
  global marker
  assert self.__class__ is A
  marker = 7
A()
'''
    cases = {
        'plain_class_identity': (plain, 'plain_class'),
        'different_plain_class_identity': (plain.replace(' is A', ' is B'), 'plain_class'),
        'unchanged': (pins[8], 'normal'),
        'false_final_assertion': (pins[8].removesuffix('== 5\n') + '== 4\n', 'normal'),
        'live_alias_and_return': (prefix + 'destination = Alias(5)\nassert destination == 5\n', 'normal'),
        'wrong_argument_binding_refuses': (prefix + 'destination = Alias()\n', 'wrong_arity'),
        'argument_assertion': (prefix + 'destination = Alias(4)\n', 'normal'),
        'new_failure_keeps_reached_write_and_destination': (prefix.replace('return x', 'assert False') + 'destination = Alias(5)\n', 'normal'),
        'other_result_refuses_after_reached_write': (prefix.replace('return x', 'return "foreign"') + 'destination = Alias(5)\n', 'return_refusal'),
        'wrong_live_base_refuses': (prefix.replace('Base = int', 'Base = object') + 'destination = Alias(5)\n', 'base_refusal'),
        'native_allocation_is_not_emulated': (pins[8].replace('return 5', 'return int.__new__(cls, 5)'), 'compile_refusal'),
        'optional_default_refuses': (prefix.replace('cls, x', 'cls, x=5') + 'destination = Alias(5)\n', 'compile_refusal'),
        'float_return_and_class_observation_outside_slice': (pins[7], 'compile_refusal'),
    }
    expected, stock_results, snippets = {}, {}, []
    quote = emitter['quote']
    for i, (label, (source, profile)) in enumerate(cases.items()):
        steps = 0
        if profile == 'compile_refusal':
            expected[label] = True
        else:
            stock, entered = oracle(source)
            stock_results[label] = dict(result=stock, entered=entered)
            result = dict(stock)
            steps = entered.count('__new__')
            if profile == 'wrong_arity':
                assert stock['error'] == ['TypeError', "A.__new__() missing 1 required positional argument: 'x'"]
                result['error'] = 'profile refusal'
            elif profile == 'return_refusal':
                assert stock == dict(destination='foreign', marker=8, error=None, shape=True)
                result.update(destination=13, error='profile refusal')
            elif profile == 'base_refusal':
                assert stock['shape'] is False
                result.update(destination=13, marker=None, error='profile refusal')
                steps = 0
            expected[label] = dict(ordinary=result, seeded=result)
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def int_new_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval intNewCheck {quote(label)} {quote(profile)} {steps} int_new_{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN, snippets)
    assert rows.keys() == expected.keys()
    for name in rows:
        assert rows[name] == expected[name], (name, rows[name], expected[name])
    args.output.write_text(json.dumps({'stock': stock_results, 'lean': rows}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} int subclass return/failure/refusal controls in Ordinary and Seeded')


if __name__ == '__main__':
    main()
