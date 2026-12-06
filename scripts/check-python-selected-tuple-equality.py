#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Stage the explicit publication and run the standalone tuple continuation."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTROL = runpy.run_path(str(ROOT / 'scripts/check-python-saved-default-helper-actual.py'))
LEAF = 'Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Defs'
PREAMBLE = CONTROL['REPLAY']['PREAMBLE'].replace('module\n', f'module\nimport {LEAF}\nmeta import {LEAF}\n', 1)
LEAN = CONTROL['LEAN'].split('open Core.Module.SeededCall (Namespace)', 1)[0] + r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite (HeapTable)
open Core.Module.SeededCall (Namespace)
open SelectedTupleEquality (Site)

private def bindingSpace (profile : String) : Namespace :=
  ⟨[], match profile with
    | "empty" => []
    | "other" => [("___assertEqual", .helper .assertIs)]
    | "shadow" => [("___assertEqual", .int 42)]
    | _ => [("___assertEqual", .helper .assertEqual)]⟩

private def boundary {scope : Source.Scope} : List (Instruction scope) → Option (Nat × String × Core.Module.Functions.TopFunction × Option Site)
  | .publish name fn :: .nestedCall destination outer args :: tail =>
    if args.any (fun | .argumentTuple _ => true | _ => false) then
      some (0, name, fn, Site.check? destination outer args)
    else (boundary (.nestedCall destination outer args :: tail)).map (fun (i,n,f,s) => (i+1,n,f,s))
  | _ :: rest => (boundary rest).map (fun (i,n,f,s) => (i+1,n,f,s))
  | [] => none

private def summarize (tag profile : String) (fuel : Nat) (source : Source.Module) : IO Unit := do
  let .ok compiled := compile source | throw (IO.userError "compile")
  let some (index, name, fn, checked) := boundary compiled.instructions | throw (IO.userError "no published tuple boundary")
  let data ← match checked with
    | none => pure (Json.mkObj [("shape", toJson ("refused" : String))])
    | some site => do
      let (_, initial) := Heap.empty.allocate (.int 37)
      let space := bindingSpace profile
      let earlier := compiled.instructions.take index
      let (_, .finished before .normal) := runPrefix compiled.table 512
            (.ready (Seeded.callbackSession space initial) earlier) | throw (IO.userError "Ordinary prefix")
      let context : Seeded.CallContext := { table := compiled.table, heap := initial, fuel := 96 }
      let reached := Seeded.runInstructionsIn space context earlier
      let .ok () := reached.completion | throw (IO.userError "Seeded prefix")
      let pending := { context with heap := reached.heap, fuel }
      let (publication, after) := Seeded.effect (scope := compiled.checked.tree.scope) reached.residual pending (.publish name fn)
      let .ok (some (boundName, descriptor)) := publication.binding | throw (IO.userError "Seeded publication")
      let seededSpace := reached.residual.bindGlobal boundName descriptor
      let witnessed := if profile == "unrecorded" then { pending with heap := after }
        else ({ pending with heap := after }).recordPublication fn
      let ordinary := SelectedTupleEquality.runPublished before compiled.table fuel name fn site
      let (seeded, seededHeap) := SelectedTupleEquality.runSeeded seededSpace witnessed site
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let finite := finiteHeap before.heap
      let (projected, finiteState) := SelectedTupleEquality.runPublishedFinite before rows finite fuel name fn site
      let view := fun (observation : SelectedTupleEquality.Observation) => Json.mkObj [
        ("completion", toJson (reprStr observation.completion)), ("heap", viewHeap observation.heap),
        ("entries", toJson (observation.events.filterMap fun | .enter (.function f) => some f.code.key | _ => none)),
        ("events", toJson (observation.events.map fun e => match e with
          | .enter _ => "enter" | .resume _ => "resume" | .complete _ => "complete" | .fault _ => "fault")),
        ("inner", toJson (observation.inner.map fun e => e.toOption.map viewValue)),
        ("address", toJson (observation.inner.bind fun e => match e with
          | .ok (.tupleObject object) => object.address | _ => none)),
        ("helper", toJson (observation.helper.map fun h => Json.arr #[viewValue h.actual, viewValue h.expected, toJson (reprStr h.comparison)]))]
      let receipts := seeded.calls.map fun event => Json.arr #[toJson event.callee, toJson (reprStr event.observation.result), toJson event.observation.caught.isSome]
      let second := SelectedTupleEquality.runPublished { before with heap := ordinary.heap } compiled.table fuel name fn site
      let secondAddress := second.inner.bind fun r => match r with
        | .ok (.tupleObject object) => object.address | _ => none
      pure (Json.mkObj [("standalone", view ordinary), ("finite", view projected),
        ("finite_started", toJson finiteState.isSome), ("seeded", toJson (reprStr seeded.binding)),
        ("seeded_heap", viewHeap seededHeap), ("receipts", toJson receipts),
        ("prior_receipts", toJson (reached.calls.map (·.callee))), ("second_address", toJson secondAddress),
        ("second_heap", viewHeap second.heap)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path",toJson tag),("data",data)]).compress)

private def rawGuards : IO Unit := do
  let fn : Core.Module.Functions.TopFunction := ⟨⟨0, ⟨0,0,0⟩⟩, rfl⟩
  let site : Site := ⟨"outer", "inner", [], [11]⟩
  let selected : SelectedTupleEquality.Selected := ⟨site, .assertEqual, fn.closure⟩
  let (_, heap) := Heap.empty.allocate (.int 37)
  let bad : Value := .tupleObject ⟨some 1, [.int 11]⟩
  let reached := fun state => SelectedTupleEquality.settle selected (fun _ => none) [] state
  let cases := [("dangling", reached (.finished heap (.ok bad))),
    ("host_fault", reached (.faulted heap [] .unsupportedPreparedCall)),
    ("cutoff", reached (.delivering heap [] (.ok bad))),
    ("raised", reached (.finished heap (.error (.nameError "missing"))))]
  let data := Json.mkObj (cases.map fun (label, result) =>
    let (settled, after) := SelectedTupleEquality.settleSeeded .empty site result
    (label, Json.mkObj [("completion", toJson (reprStr result.completion)), ("heap", viewHeap after),
      ("helper", toJson result.helper.isSome), ("receipts", toJson (settled.calls.map (·.callee)))]))
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path",toJson ("raw" : String)),("data",data)]).compress)
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    fixture = args.upstream / 'tests/python/programs/original/lambda-py/python-reference/functions/lambda_defaults.py'
    raw = fixture.read_bytes()
    fixture_digest = 'c2aa209100a8ae099b184ec029e945af540ba89cd30def7acdae1502f2e40849'
    prefix_digest = 'b726b505a2bcce6d0acf7075a8c68532d259407e450a51b9e14471c2c13569cf'
    assert hashlib.sha256(raw).hexdigest() == fixture_digest
    exact = b''.join(raw.splitlines(keepends=True)[:10])
    assert hashlib.sha256(exact).hexdigest() == prefix_digest
    simple = 'f2=lambda a,b=2,c=3:(a,b,c)\n'
    call = '___assertEqual(f2(11),(11,2,3))\n'
    cases = {
        'exact': ('equal',96,exact.decode()),
        'omit': ('equal',96,simple+call),
        'partial': ('equal',96,simple+'___assertEqual(f2(11,22),(11,22,3))\n'),
        'full': ('equal',96,simple+'___assertEqual(f2(11,22,33),(11,22,33))\n'),
        'unequal': ('equal',96,simple+'___assertEqual(f2(11),(11,9,3))\n'),
        'length': ('equal',96,simple+'___assertEqual(f2(11),(11,2))\n'),
        'order': ('equal',96,simple+'___assertEqual(f2(11),(2,11,3))\n'),
        'missing': ('empty',96,simple+call),
        'missing_inner': ('equal',96,simple+'___assertEqual(absent(11),(11,2,3))\n'),
        'other': ('other',96,simple+call),
        'shadow': ('shadow',96,simple+call),
        'unrecorded': ('unrecorded',96,simple+call),
        'arity': ('equal',96,simple+'___assertEqual(f2(),(11,2,3))\n'),
        'cutoff_before_entry': ('equal',0,simple+call),
        'cutoff_after_alloc': ('equal',2,simple+call),
        'outside_body': ('equal',96,'f2=lambda a,b=2,c=3:a\n'+call),
        'outside_expected': ('equal',96,simple+'___assertEqual(f2(11),(11,True,3))\n'),
        'outside_actual': ('equal',96,simple+'___assertEqual(f2(True),(1,2,3))\n'),
        'outside_tail': ('equal',96,simple+'___assertEqual(f2(11),(11,2,3,4))\n'),
    }
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](
        args.upstream, names=('___assertEqual','___assertIs'))
    model_src, stock = [], {}
    for i, (tag, (profile, fuel, source)) in enumerate(cases.items()):
        _, mark, sent = CONTROL['EMIT'](ast.parse(source),source).partition('public def pythonSource')
        assert mark
        model_src.append(f'section\nopen Source\nprivate def src{i}' + sent.replace(' : Module ',' : Source.Module ',1)
                         + f'\n#eval summarize "{tag}" "{profile}" {fuel} src{i}\nend\n')
        builtins = {}
        if profile != 'empty':
            builtins['___assertEqual'] = 42 if profile == 'shadow' else helpers['___assertIs' if profile == 'other' else '___assertEqual']
        events, objects = [], []

        def trace(frame, event, _):
            if event == 'call':
                if frame.f_code in (helpers['___assertEqual'].__code__, helpers['___assertIs'].__code__):
                    events.append('helper')
                    objects.append(tuple(frame.f_locals.values()))
                elif frame.f_code.co_filename == tag and frame.f_code.co_name == '<lambda>':
                    events.append('inner')
            return trace

        sys.settrace(trace)
        try:
            exec(compile(source,tag,'exec'),{'__builtins__':builtins})
        except (NameError,TypeError,AssertionError) as failure:
            outcome = [type(failure).__name__, *failure.args]
        else:
            outcome = None
        finally:
            sys.settrace(None)
        stock[tag] = dict(outcome=outcome, events=events, operands=objects,
                          distinct=bool(objects and objects[-1][0] is not objects[-1][1]))
    checked = CONTROL['REPLAY']['run_batch'](ROOT,PREAMBLE+LEAN,model_src+['#eval rawGuards'])
    raw = checked.pop('raw')
    for label, row in raw.items():
        assert row['heap']['cells'] == [37] and not row['helper'], (label,row)
        assert row['receipts'] == (['inner'] if label in ('raised','dangling') else []), (label,row)
    assert '.Fault.unsupportedEqualityOperands' in raw['dangling']['completion']
    assert '.Fault.unsupportedPreparedCall' in raw['host_fault']['completion']
    assert '.Stop.cutoff' in raw['cutoff']['completion'] and '.RuntimeError.nameError' in raw['raised']['completion']
    for tag, row in checked.items():
        if tag in ('outside_actual','outside_expected','outside_tail'):
            assert row == {'shape':'refused'}, (tag,row)
            continue
        ordinary = row['standalone']
        assert ordinary == row['finite'] and not ordinary['heap']['writes'], (tag,row)
        if tag != 'unrecorded':
            assert ordinary['heap'] == row['seeded_heap'], (tag,row)
        else:
            assert row['seeded_heap']['cells'] == [37], (tag,row)
        assert ordinary['heap']['cells'][0] == 37 and not any(caught for _,_,caught in row['receipts'])
        if tag in ('exact','omit','partial','full','unequal','length','order','unrecorded'):
            actual, expected = stock[tag]['operands'][-1]
            assert stock[tag]['distinct'] and ordinary['address'] == 1 and row['second_address'] == 2
            assert ordinary['events'] == ['enter','resume','complete']
            assert ordinary['helper'][:2] == [{'address':1,'items':list(actual)},list(expected)], (tag,ordinary)
            assert ordinary['heap']['cells'] == [37,list(actual)] and row['second_heap']['cells'] == [37,list(actual),list(actual)]
            if tag != 'unrecorded':
                assert [r[0] for r in row['receipts']] == ['f2','___assertEqual'] and 'address := some 1' in row['receipts'][0][1]
                if stock[tag]['outcome'] is None:
                    assert row['seeded'] == 'Except.ok none' and ordinary['completion'] == 'Except.ok ()'
                else:
                    assert stock[tag]['outcome'] == ['AssertionError',(actual,expected)]
                    assert '.Stop.unequal' in ordinary['completion'] and '.AssertionArgument.tuplePair' in row['receipts'][1][1]
            else:
                assert row['receipts'] == [] and '.ModuleFailure.unsupported' in row['seeded']
        elif tag == 'arity':
            assert ordinary['entries'] == [] and ordinary['helper'] is None and ordinary['heap']['cells'] == [37]
            assert stock[tag]['outcome'][0] == 'TypeError' and '.RuntimeError.positionalArity 1 0' in ordinary['completion']
            assert [r[0] for r in row['receipts']] == ['f2'] and '.RuntimeError.positionalArity 1 0' in row['seeded']
        elif tag.startswith('cutoff'):
            assert ordinary['entries'] == ([0] if tag.endswith('alloc') else []) and ordinary['inner'] is None
            assert ordinary['heap']['cells'] == ([37,[11,2,3]] if tag.endswith('alloc') else [37])
            assert ordinary['completion'].endswith('.Stop.cutoff)') and row['receipts'] == []
        else:
            assert ordinary['entries'] == [] and ordinary['heap']['cells'] == [37] and row['receipts'] == []
            if tag in ('missing','missing_inner'):
                name = '___assertEqual' if tag == 'missing' else 'absent'
                assert stock[tag]['outcome'][0] == 'NameError' and f'.RuntimeError.nameError "{name}"' in ordinary['completion']
            else:
                assert ordinary['completion'].endswith('.Stop.unsupported)')
    assert checked['exact']['prior_receipts'] == ['f1','___assertEqual','f1','___assertEqual']
    args.output.write_text(json.dumps(dict(fixture=fixture_digest,prefix=prefix_digest,cpython=stock,model=checked,raw=raw),indent=2)+'\n')
    print(f'{len(cases)} selected tuple continuation differential, priority, receipt and projection controls passed; {len(raw)} raw settlement guards passed')


if __name__ == '__main__':
    main()
