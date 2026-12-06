#!/usr/bin/env python3
"""Exercise normal module dispatch on the exact saved-tuple lambda prefix."""
import argparse
import ast
import dis
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-saved-default-helper-actual.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].split('open Core.Module.SeededCall (Namespace)', 1)[0] + r'''
open Core.Closure (Heap Value)
open Core.Module.SeededCall (Namespace)

private def spaceFor (profile : String) : Namespace :=
  let classes : List (String × Core.Module.SeededCall.Value) := [("AssertionError", .exceptionClass .assertionError),
    ("Exception", .exceptionClass .exception), ("TypeError", .exceptionClass .typeError)]
  let helper : List (String × Core.Module.SeededCall.Value) := [("___assertEqual", .helper .assertEqual)]
  match profile with
  | "empty" => ⟨classes, []⟩
  | "preamble" => ⟨helper ++ classes, []⟩
  | _ => ⟨classes, helper⟩

private def pairs : Option Core.Closure.ExceptionInstance → Json
  | some (.assertionTuplePair actual expected) => Json.arr #[Json.arr #[viewValue (.tupleObject actual), viewValue (.tuple expected)]]
  | _ => Json.null

private def eventsView (events : List Core.Closure.Executor.Event) : Json :=
  toJson (events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none)

private def resultView {scope : Source.Scope} (result : List Core.Closure.Executor.Event × State scope) : Json :=
  let (events, state) := result
  match state with
  | .finished reached completion =>
    let saved := match reached.globals "saved" with | some (.exceptionInstance value) => some value | _ => none
    Json.mkObj [("entries", eventsView events), ("events", Json.arr (events.map viewEvent).toArray),
      ("completion", toJson (reprStr completion)), ("propagated", pairs completion.handlerInstance?),
      ("saved", pairs saved), ("heap", viewHeap reached.heap), ("f2", toJson (reached.globals "f2").isSome),
      ("cleanup", toJson ((reached.globals "cleanup").map viewValue)),
      ("wrong", toJson (reached.globals "wrong").isSome), ("caught", toJson (reached.globals "caught").isSome)]
  | .selectedTupleCall progress .. =>
    let heap := match progress.active.project with
      | .running heap .. | .delivering heap .. | .receiving heap .. | .finished heap .. | .faulted heap .. => heap
    Json.mkObj [("cutoff", toJson true), ("entries", eventsView events), ("heap", viewHeap heap), ("selected", toJson true)]
  | _ => Json.mkObj [("cutoff", toJson true), ("entries", eventsView events)]

private def witnessTrace {scope : Source.Scope} (step : State scope → List Core.Closure.Executor.Event × State scope) :
    Nat → State scope → List Json
  | 0, _ => []
  | n+1, state =>
    let tail := fun _ : Unit => witnessTrace step n (step state).2
    match state with
    | .finished .. => []
    | .afterPublication session descriptor candidate _ =>
      Json.mkObj [("step", toJson (if candidate.enterTry then "try-entry" else "published")),
        ("code", toJson descriptor.code.key), ("heap", viewHeap session.heap),
        ("live", toJson (match session.heap.lookupGlobal session.globals candidate.site.inner with
          | some (.function value) => decide (value = descriptor) | _ => false))] :: tail ()
    | .selectedTupleCall progress _ _ =>
      Json.mkObj [("step", toJson (match progress.active with | .ordinary _ => "ordinary" | .finite .. => "finite")),
        ("code", toJson progress.selected.closure.code.key)] :: tail ()
    | _ => tail ()

private def staleOverlay {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable) : Nat → State scope → Bool
  | 0, _ | _, .finished .. => false
  | _+1, .afterPublication session published candidate remaining =>
    match session.globals "other" with
    | some (.function value) =>
      if value = published then false else
        let changed := { session with heap := session.heap.writeGlobal candidate.site.inner (.function value) }
        match (advance table (.afterPublication changed published candidate remaining)).2 with
        | .calling .. => true
        | _ => false
    | _ => false
  | fuel+1, state => staleOverlay table fuel (advance table state).2

private def summarize (tag profile : String) (source : Source.Module) : IO Unit := do
  let data := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled => Id.run do
      let (_, heap) := Heap.empty.allocate (.int 37)
      let space := spaceFor profile
      let initial := State.ready (Seeded.callbackSession space heap) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry,key) => rows.insert key entry) ∅
      let ordinary := runPrefix compiled.table 256 initial
      let finite := runPrefixFinite rows 256 initial
      let prior := Seeded.run space compiled heap 256
      return Json.mkObj [("ordinary", resultView ordinary), ("finite", resultView finite),
        ("ordinary_path", toJson (witnessTrace (advance compiled.table) 256 initial)),
        ("finite_path", toJson (witnessTrace (advanceFinite rows) 256 initial)),
        ("cutoff_parity", toJson ((List.range 40).all fun fuel =>
          resultView (runPrefix compiled.table fuel initial) == resultView (runPrefixFinite rows fuel initial))),
        ("selected_cutoffs", toJson ((List.range 40).filterMap fun fuel => match runPrefix compiled.table fuel initial with
          | (events, state@(.selectedTupleCall ..)) => some (resultView (events, state)) | _ => none)),
        ("stale_overlay_fallback",toJson (staleOverlay compiled.table 128 initial)),
        ("seeded",toJson (reprStr prior.completion)), ("seeded_heap",viewHeap prior.heap),
        ("receipts",toJson (prior.calls.map (·.callee)))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path",toJson tag),("data",data)]).compress)
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    fixture = args.upstream / 'tests/python/programs/original/lambda-py/python-reference/functions/lambda_defaults.py'
    raw = fixture.read_bytes()
    full_hash = 'c2aa209100a8ae099b184ec029e945af540ba89cd30def7acdae1502f2e40849'
    prefix_hash = 'b726b505a2bcce6d0acf7075a8c68532d259407e450a51b9e14471c2c13569cf'
    assert hashlib.sha256(raw).hexdigest() == full_hash
    prefix = b''.join(raw.splitlines(keepends=True)[:10])
    assert hashlib.sha256(prefix).hexdigest() == prefix_hash
    exact = prefix.decode()
    ops = [(op.opname, op.argval) for op in dis.get_instructions(compile(exact, fixture.name, 'exec'))
           if op.positions.lineno == 10 and op.opname in ('LOAD_NAME', 'LOAD_CONST', 'CALL')]
    assert ops == [('LOAD_NAME','___assertEqual'),('LOAD_NAME','f2'),('LOAD_CONST',11),('CALL',1),
                   ('LOAD_CONST',(11,2,3)),('CALL',2)]
    helper = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](
        args.upstream, names=('___assertEqual',))['___assertEqual']
    simple = 'f2=lambda a,b=2,c=3:(a,b,c)\n'
    eq = '___assertEqual(f2(11),(11,2,3))\n'
    neq = '___assertEqual(f2(11),(11,9,3))\n'
    caught = 'except AssertionError as caught:\n    saved=caught\n'
    wrong = 'except TypeError:\n    wrong=1\n'
    cleanup = 'finally:\n    cleanup=1\n'
    stem = simple+'try:\n    '
    cases = {
        'exact_builtin': ('builtin', exact), 'exact_preamble': ('preamble', exact), 'exact_empty': ('empty', exact),
        'publication_only': ('builtin', simple), 'direct_mismatch': ('builtin', simple+neq),
        'match': ('builtin', stem+neq+caught+cleanup),
        'superclass': ('builtin', stem+neq+caught.replace('AssertionError','Exception')+cleanup),
        'negative_first': ('builtin', stem+neq+wrong+caught+cleanup),
        'reraise': ('builtin', stem+neq+caught+'    raise\n'+cleanup),
        'unmatched': ('builtin', stem+neq+wrong+cleanup),
        'success_try': ('builtin', stem+eq+caught+'else:\n    cleanup=1\n'),
        'arity': ('builtin', stem+eq.replace('f2(11)', 'f2()')+caught+cleanup),
        'missing_outer': ('empty', simple+eq),
        'shadow': ('builtin', '___assertEqual=42\n'+simple+eq),
        'stale': ('builtin', simple+'marker=0\n'+eq),
        'substituted': ('builtin', 'other=lambda a,b=9,c=3:(a,b,c)\n'+simple+'f2=other\n'+eq),
        'try_after_write': ('builtin', stem+'marker=0\n    '+eq+caught),
        'other_publication': ('builtin', simple+'other=lambda a,b=9,c=3:(a,b,c)\n'+eq),
        'overlay_control': ('builtin', 'other=lambda a,b=9,c=3:(a,b,c)\n'+simple+eq),
    }
    stock, items = {}, []
    for i, (label, (profile, source)) in enumerate(cases.items()):
        builtins = {'AssertionError': AssertionError, 'Exception': Exception, 'TypeError': TypeError}
        env = {'__builtins__': builtins}
        if profile != 'empty':
            (env if profile == 'preamble' else builtins)['___assertEqual'] = helper
        trace_log, operands = [], []

        def trace(frame, event, detail):
            if frame.f_code is helper.__code__ and event == 'call':
                operands.append(tuple(frame.f_locals.values()))
                trace_log.append('helper')
            elif frame.f_code.co_filename == label and frame.f_code.co_name == '<lambda>':
                if event == 'call':
                    trace_log.append('entry')
                elif event == 'return':
                    trace_log.append(['return', detail])
            return trace

        sys.settrace(trace)
        try:
            exec(compile(source, label, 'exec', dont_inherit=True, optimize=0), env)
        except (AssertionError, NameError, TypeError) as exc:
            error = exc
        else:
            error = None
        finally:
            sys.settrace(None)
        assert 'caught' not in env and 'wrong' not in env
        saved = env.get('saved')
        if label == 'reraise':
            assert error is saved and saved is not None
        for instance in (error, saved):
            if isinstance(instance, AssertionError):
                assert len(instance.args) == 1 and len(instance.args[0]) == 2
                assert all(item is actual for item, actual in zip(instance.args[0], operands[-1]))
        if label.startswith('exact_') and profile != 'empty':
            assert trace_log[-3:] == ['entry', ['return', (11,2,3)], 'helper']
            assert operands[-1][0] is not operands[-1][1]
        stock[label] = dict(outcome=None if error is None else type(error).__name__,
            args=None if error is None else error.args, saved=None if saved is None else saved.args,
            cleanup=env.get('cleanup'), f2='f2' in env, trace=trace_log, operands=operands)
        _, marker, body = PEER['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        items.append(f'section\nopen Source\nprivate def src{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                     + f'\n#eval summarize "{label}" "{profile}" src{i}\nend\n')
    stock = json.loads(json.dumps(stock))
    model = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, items)
    bypass = {'shadow', 'stale', 'substituted', 'try_after_write', 'other_publication'}
    for label, row in model.items():
        assert 'compiler' not in row, (label, row)
        ordinary, finite, peer = row['ordinary'], row['finite'], stock[label]
        assert ordinary == finite and row['cutoff_parity'], (label, row)
        assert [{**step, 'step':'finite' if step['step']=='ordinary' else step['step']} for step in row['ordinary_path']] == row['finite_path']
        armed = [step for step in row['ordinary_path'] if step['step'] == 'published']
        selected = any(step['step'] == 'ordinary' for step in row['ordinary_path'])
        assert all(step['live'] and step['heap']['cells'] == [37] for step in armed)
        assert not ordinary['caught'] and not ordinary['wrong'] and ordinary['f2'] == peer['f2']
        assert row['stale_overlay_fallback'] == (label == 'overlay_control'), (label, row)
        if label in bypass:
            assert not selected and ('.Fault.unsupportedEqualityOperands' in ordinary['completion'] if label != 'shadow'
                else '.RuntimeError.notCallable' in ordinary['completion']), (label, row)
            continue
        assert ordinary['cleanup'] == peer['cleanup'], (label, row)
        assert len(ordinary['entries']) == peer['trace'].count('entry')
        assert selected == (label not in ('exact_empty', 'publication_only', 'missing_outer'))
        assert ordinary['heap']['writes'] == []
        if peer['outcome'] is None:
            assert ordinary['completion'].endswith('.Completion.normal'), (label, row)
        elif peer['outcome'] == 'AssertionError':
            assert '.ExceptionInstance.assertionTuplePair' in ordinary['completion']
        else:
            assert ('.RuntimeError.nameError "___assertEqual"' if peer['outcome'] == 'NameError'
                    else '.RuntimeError.positionalArity 1 0') in ordinary['completion'], (label,row)
        for field, other_field in (('saved','saved'), ('propagated','args')):
            reference = peer[other_field] if other_field == 'saved' or peer['outcome'] == 'AssertionError' else None
            value = ordinary[field]
            if reference is None:
                assert value is None
            else:
                assert value == [[{'address':1,'items':reference[0][0]},reference[0][1]]]
        if label.startswith('exact_') and label != 'exact_empty':
            assert ordinary['entries'] == [0,0,1] and ordinary['heap']['cells'] == [37,[11,2,3]]
            assert armed[0]['code'] == 1 and '.ModuleFailure.unsupported' in row['seeded']
            assert row['seeded_heap']['cells'] == [37] and row['receipts'] == ['f1','___assertEqual','f1','___assertEqual','f2']
            cutoffs = row['selected_cutoffs']
            assert cutoffs[0]['entries'] == [0,0] and cutoffs[0]['heap']['cells'] == [37]
            assert cutoffs[-1]['entries'] == [0,0,1] and cutoffs[-1]['heap']['cells'] == [37,[11,2,3]]
    args.output.write_text(json.dumps(dict(fixture=full_hash, prefix=prefix_hash, line10=ops, stock=stock, model=model),indent=2)+'\n')
    print(f'{len(cases)} live module selected-tuple CPython, Finite, fuel, handler and fallback controls passed')


if __name__ == '__main__':
    main()
