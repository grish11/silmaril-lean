#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare the prepared CPython 3.13.5 types profile with stock Python."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import types

PINS = {
    5: '46ffb1ae3bcd58b53251700d16e72a2f4b36afa0c84be5ce569909918ffcefae',
    6: 'b5410c9e8894dbd9d30d0d2d4e59a362ad7ae75845f34ea760e42ee722f1ad1d',
}
PREFIXES = {
    5: {
        5: 'add279943022ac4faf3516208cbaea280282e35c71acfebbdf62de0f84d29ab2',
        7: '45f9c9b987b78f73b63bdfcd167d55b0cde2803387fc8dd8623a2e2c50f25b1f',
        9: 'f6b196338df06e21cc76c56317b95c852a352e86de9672a9a763b16d72a6d0bc',
        10: '1925aff47a2710c18466233bc4ff764c5cbd468a063b2341c9488ace2cbea4ae',
        11: 'b81572cc833b9cd9e991326233643efc7d598e4d8ccd8c93bddc0b516521d500',
        21: '22cdcfe1be3afbf5e4ed4151afd6a8845c8aff618e594c98a1e144b98840a627',
        23: '2c4de840a185f67451718360c5766d6549fcb0221b206ec999f820bac3e75f94',
    },
    6: {
        5: '761725086c53397b81427b6daf3bb0d267537a4bd7953f4bba76b8745735613a',
        7: 'e150ba2ace37dcbcca9ea5d1b5ca872012ea618fc91c2c82a314fa1146b92ad1',
        9: 'b52b98c8e43b96a61c0cbee4d6dbcb08a96f303c9bbd68db46bdee80258c832f',
        10: '1b15ef8dbfa9482cc35328e06369e3e41b8b25da024d2b0f354eae919f806c33',
        19: '0b6867fdbf236502dd0f1b642e01a520ff0af0d6079b83f60b15ecdd14e8e9a6',
        21: '293be3b13f8b36122289265e2c18a8a97acc0f5b39f548a93aa31e5e48b521ae',
    },
}
SHADOW = 'GeneratorType = 19\n'
NAMES = ['types', 'held', 'again', 'selected', 'marker', 'entered']
LEAN = r'''
private def stockTypesValue (heap : Heap) : Value → Json
  | .localModule value => toJson (if value == Core.Closure.LocalModule.stockTypes3135 then "stock types" else "local types")
  | .stockBuiltin .generatorType => toJson "generator class"
  | .collectedTuple tuple => match Core.Closure.Dispatch.readCollectedTuple heap tuple with
    | some [.stockBuiltin .generatorType] => toJson "one generator class"
    | _ => toJson "other collected tuple"
  | .stockObject _ => toJson "object instance"
  | .int n => toJson n
  | _ => toJson "other"

private def stockTypesView (heap : Heap) (lookup : String → Option Value) (error : Json) : Json :=
  let saved := ["types", "held", "again", "selected", "marker", "entered"]
  Json.mkObj [("cells", toJson heap.next), ("error", error), ("bindings", Json.mkObj
    (saved.map fun name => (name, (lookup name).elim Json.null (stockTypesValue heap))))]

private def stockTypesCheck (label mode : String) (source shadow : Source.Module) : IO Unit := do
  let manifest := match mode with
    | "none" => none
    | "shadow" => LocalModules.Manifest.check [⟨"types", "/shadow/types.py", shadow⟩]
    | _ => some LocalModules.Manifest.stockTypes3135
  if mode == "shadow" && manifest.isNone then throw (IO.userError "invalid shadow manifest")
  let result ← match compileWithLocalModules source manifest with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let space := Seeded.linkedClassSeed ⟨[], [("object", .stockObjectClass), ("int", .builtin .int),
        ("float", .builtin .float), ("TypeError", .exceptionClass .typeError),
        ("AttributeError", .exceptionClass .attributeError)]⟩ (Core.Text.ofString "__main__")
      let (_, state) := Run.runPrefix compiled.table 4096
        (.ready (Seeded.callbackSession space .empty) compiled.instructions)
      let .finished reached completion := state | throw (IO.userError (label ++ ": unsettled"))
      let error := match completion with
        | .normal => Json.null
        | .raised value => runtimeView value
        | .assertionError => errorView (.empty .assertionError)
        | other => toJson (reprStr other)
      let ordinary := stockTypesView reached.heap reached.globals error
      let seeded := Seeded.run space compiled
      let error := match seeded.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime value)) => runtimeView value
        | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
        | .error other => toJson (reprStr other)
      let observed := stockTypesView seeded.heap
        (fun name => (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?) error
      pure (Json.mkObj [("ordinary", ordinary), ("seeded", observed)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)
'''


def observe(source, profile):
    if profile == 'shadow':
        # Independent cold stock resolution of another source file, not the Lean provider.
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, 'types.py').write_text(SHADOW)
            snippet = ('import sys\nassert "types" not in sys.modules\n' +
                       f'sys.path.insert(0, {directory!r})\nspace = {{"__name__": "__main__"}}\n' +
                       f'exec({source!r}, space)\nassert space["held"].__file__.startswith({directory!r})\n' +
                       'print(space["selected"])\n')
            selected = int(subprocess.check_output([sys.executable, '-IBS', '-c', snippet], text=True))
        return dict(error=None, bindings=dict.fromkeys(NAMES) | {'held': 'local types', 'selected': selected})
    space = {'__name__': '__main__'}
    error = None
    try:
        exec(compile(source, '<types profile>', 'exec'), space)
    except (AssertionError, AttributeError, ImportError, NameError, TypeError) as exc:
        error = [type(exc).__name__, str(exc)]
    def view(value):
        if value is types:
            return 'stock types'
        if value is types.GeneratorType:
            return 'generator class'
        if type(value) is tuple and len(value) == 1 and value[0] is types.GeneratorType:
            return 'one generator class'
        if type(value) is object:
            return 'object instance'
        return value if type(value) in (int, type(None)) else 'other'
    return dict(error=error, bindings={name: view(space.get(name)) for name in NAMES})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    assert hashlib.sha256(Path(types.__spec__.origin).read_bytes()).hexdigest() == (
        '74516af714d270b59d67e5ae5e60a02cb4ff32ecdd373e165ad1d780fbfd2c5d')
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    def definition(name, source):
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        return 'private def ' + name + tail.replace(' : Module ', ' : Source.Module ', 1)

    held = 'import types as held\n'
    retain = 'def retain(item):\n global entered\n entered = 7\n return item\n'
    pack = 'def pack(*items): return items\n'
    normal = (None, 'both', 0)
    cases = {
        'imports_are_aliases': (held + 'import types as again\nassert held is again\n'
            'assert held.GeneratorType is again.GeneratorType\nselected = again.GeneratorType\n', 'stock', *normal),
        'reimport_restores_binding': ('import types\nheld = types\ntypes = object()\nimport types\n'
            'assert types is held\nselected = types.GeneratorType\n', 'stock', None, 'both', 1),
        'global_import_name_is_not_hook': ('__import__ = 3\n' + held + 'selected = held.GeneratorType\n', 'stock', *normal),
        'module_shadow_is_live': ('import types\nheld = types\ntypes = object()\nselected = 17\n'
            'selected = types.GeneratorType\n', 'stock', None, 'both', 1),
        'saved_alias_survives_shadow': ('import types\nheld = types\ntypes = object()\n'
            'selected = held.GeneratorType\n', 'stock', None, 'both', 1),
        'same_named_local_module_has_no_stock_provenance': (held + 'selected = held.GeneratorType\n', 'shadow', *normal),
        'generator_reaches_fixed_argument': (held + retain + 'selected = retain(held.GeneratorType)\n',
            'stock', None, 'ordinary', 0),
        'generator_reaches_collector': (held + pack + 'selected = pack(held.GeneratorType)\n', 'stock', None, 'ordinary', 1),
        'proved_deleted_member': (held + 'selected = 17\nselected = held._g\n', 'stock', *normal),
        'unmodeled_existing_export_is_not_missing': (held + 'selected = 17\nselected = held.BuiltinFunctionType\n',
            'stock', 'unsupportedPreparedCall', 'both', 0),
        'unmodeled_lazy_export': (held + 'selected = held.CapsuleType\n', 'stock', 'unsupportedPreparedCall', 'both', 0),
        'missing_callee_beats_member_error': (held + 'absent(held._g)\n', 'stock', *normal),
        'member_error_beats_noncallable': (held + 'bad = 3\nbad(held._g)\n', 'stock', *normal),
        'first_argument_error_beats_member_error': (held + 'def keep(x, y): return y\nkeep(missing, held._g)\n', 'stock', *normal),
        'argument_rebind_precedes_live_member_read': (held + 'import types as again\nshadow = object()\n'
            'def switch():\n global again, marker\n again = shadow\n marker = 7\n return 0\n'
            'def keep(x, y): return y\nselected = 17\nselected = keep(switch(), again.GeneratorType)\n',
            'stock', None, 'ordinary', 1),
        'native_constructor_refused': (held + 'selected = held.GeneratorType\nselected()\n',
            'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'native_layout_refused': (held + 'selected = held.GeneratorType\nclass Child(selected): pass\n',
            'stock', 'unsupportedClass', 'both', 0),
        'qualified_metadata_is_not_admitted': (held + 'selected = held.__spec__\n', 'stock', 'reject', 'compile', 0),
        'from_import_not_in_stock_profile': ('from types import GeneratorType\n', 'stock', 'localImportProfile', 'compile', 0),
        'wildcard_not_in_stock_profile': ('from types import *\n', 'stock', 'localImportProfile', 'compile', 0),
        'ambient_search_refused': ('import math\n', 'stock', 'localImportProfile', 'compile', 0),
        'direct_child_refused': ('import types.unknown\n', 'stock', 'localImportProfile', 'compile', 0),
        'default_does_not_choose_stock_provenance': (held, 'none', 'localModulesRequired', 'compile', 0),
    }
    for number, sha in PINS.items():
        raw = (args.corpus / f'tests/python/programs/original/k-python/programs/testclasses{number}.py').read_bytes()
        assert hashlib.sha256(raw).hexdigest() == sha
        for end, digest in PREFIXES[number].items():
            prefix = b''.join(raw.splitlines(keepends=True)[:end])
            assert hashlib.sha256(prefix).hexdigest() == digest
            if end <= 7:
                expected, runner, cells = normal
            elif number == 5 and end == 9:
                expected, runner, cells = None, 'ordinary', 1
            elif end == {5: 23, 6: 21}[number]:
                expected, runner, cells = 'expressionProfile', 'compile', 0
            else:
                expected, runner, cells = (('unsupportedClass', 'ordinary', 2) if number == 5
                                           else ('unsupportedPreparedCall', 'both', 0))
            cases[f'pin_{number}_through_{end}'] = (prefix.decode('ascii'), 'stock', expected, runner, cells)
        cases[f'pin_{number}_whole'] = (raw.decode('ascii'), 'stock', 'expressionProfile', 'compile', 0)
    stock, snippets = {}, []
    for index, (label, (source, profile, _, _, _)) in enumerate(cases.items()):
        stock[label] = observe(source, profile)
        snippets.append('section\nopen Source\n' + definition(f'types_{index}', source) +
                        f'\n#eval stockTypesCheck "{label}" "{profile}" types_{index} shadowSource\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN +
        '\nsection\nopen Source\n' + definition('shadowSource', SHADOW) + '\nend\n', snippets)
    assert rows.keys() == cases.keys()
    for label, row in rows.items():
        _, _, expected, runner, cells = cases[label]
        if runner == 'compile':
            assert 'rejected' in row and (expected == 'reject' or expected in row['rejected']), (label, row, expected)
            continue
        for kind in ('ordinary', 'seeded') if runner == 'both' else ('ordinary',):
            result = dict(row[kind])
            assert result.pop('cells') == cells, (label, kind, row)
            if expected:
                fault = result.pop('error')
                assert isinstance(fault, str) and (expected in fault or (kind == 'seeded' and
                    fault.endswith('.ModuleFailure.unsupported'))), (label, kind, row, expected)
                if label.startswith('pin_'):
                    assert result['bindings']['types'] == 'stock types', (label, kind, row)
                if label == 'unmodeled_existing_export_is_not_missing':
                    assert result['bindings']['selected'] == 17, row
            else:
                assert result == stock[label], (label, kind, result, stock[label])
    assert stock['pin_5_whole']['error'] is None
    assert stock['pin_6_whole']['error'] == ['AssertionError', '']
    args.output.write_text(json.dumps(dict(stock=stock, lean=rows, pins=PINS, prefixes=PREFIXES),
                                      indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} stock types provenance, identity, live lookup, exact prefix and refusal comparisons')


if __name__ == '__main__':
    main()
