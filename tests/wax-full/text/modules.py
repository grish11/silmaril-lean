#!/usr/bin/env python3
"""Check the whole-module renderings and bytes of `Wat.ModuleTests` against the reference.

Usage: modules.py WAX WASM_TOOLS MODULE_TESTS.lean

`Silmaril/Wasm/Wax/Full/Compile/Wat/ModuleTests.lean` holds, for each fixture below, the
module that the Lean renderer prints (`<fx>Wax`, `<fx>Plain`) and the bytes the Lean
resolver and writer produce (`<fx>Hex`); its `#guard`s tie them to the Lean code. This
script ties them to the reference compiler `WAX` (release v0.3.0) and to an independent
reader, `WASM_TOOLS` (1.262.0):

1. `<fx>Wax` equals `WAX -i wat -f wat --unfold FIXTURE`, comment and blank lines dropped.
2. `<fx>Plain` equals the same with `--desugar` (no Wax-only syntax).
3. `<fx>Hex` is the binary `WAX --validate FIXTURE` writes; it passes
   `WASM_TOOLS validate --features LIST` with the fixture's explicit feature list.
4. Read-back by an independent reader: `WASM_TOOLS parse` of `<fx>Plain` validates with
   the same features, and its module, printed by `WASM_TOOLS print` without custom
   sections and with compact import groups expanded to single imports, equals the
   reference binary's. Each custom section is reported `same`, `differs`, or `absent`
   (a section the reader does not produce: Wax's `target_features` comes from
   `(@feature …)`, which plain WAT drops, and `wasm-tools` does not read the
   `instr_freq`, `call_targets` and `compilation_priority` annotations).
5. Read-back by the reference reader: `WAX -i wat -f wasm` of `<fx>Wax` gives `<fx>Hex`.

Any mismatch in 1–5 is an error, and so is a custom section that `differs`, except for
the reader defects listed in `KNOWN_READER_DIFFERENCES`.
"""
import re
import subprocess
import sys
import tempfile

FIXTURES = [
    ("text", "tests/wax-full/text/text.wat", ["-X", "custom-descriptors"],
     "mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,"
     "bulk-memory,simd,gc,exceptions,memory64,multi-memory,function-references"),
    ("module", "tests/wax-full/encode/module.wat",
     ["-X", "custom-descriptors", "-X", "compact-import-section"],
     "mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,"
     "bulk-memory,simd,gc,exceptions,memory64,multi-memory,function-references,threads,"
     "custom-descriptors,custom-page-sizes,compact-imports"),
]


# Custom sections the independent reader writes differently from the reference, with the
# reason. Each is a defect of the reader, not of the rendering: the payload agrees.
KNOWN_READER_DIFFERENCES = {
    ("module", "metadata.code.branch_hint"):
        "wasm-tools 1.262.0 keys the hint to function 1, not 2; it apparently does not count the "
        "function import inside the compact import group",
}


def raw_def(lean, name):
    m = re.search(r'def ' + name + r' : String := r#"(.*?)"#', lean, re.S)
    assert m, name
    return m.group(1)


def strip_trivia(text):
    return "".join(l + "\n" for l in text.splitlines()
                   if l.strip() and not l.strip().startswith(";;"))


def run(*args, text=True):
    return subprocess.run(list(args), check=True, capture_output=True, text=text).stdout


# A small s-expression reader for `wasm-tools print` output, to expand import groups.
def tokens(s):
    i = 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif s.startswith("(;", i):
            i = s.index(";)", i) + 2
        elif c in "()":
            yield c
            i += 1
        elif c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            yield s[i:j + 1]
            i = j + 1
        else:
            j = i
            while j < len(s) and not s[j].isspace() and s[j] not in "()":
                j += 1
            yield s[i:j]
            i = j


def parse(s):
    stack = [[]]
    for t in tokens(s):
        if t == "(":
            stack.append([])
        elif t == ")":
            x = stack.pop()
            stack[-1].append(x)
        else:
            stack[-1].append(t)
    return stack[0]


def show(x):
    return "(" + " ".join(show(y) for y in x) + ")" if isinstance(x, list) else x


def expand_imports(mod):
    out = []
    for f in mod:
        if isinstance(f, list) and f[:1] == ["import"] and len(f) > 2 and isinstance(f[2], list):
            items = [x for x in f[2:] if isinstance(x, list) and x[0] == "item"]
            shared = [x for x in f[2:] if isinstance(x, list) and x[0] != "item"]
            for it in items:
                desc = it[2] if len(it) > 2 else shared[0]
                out.append(["import", f[1], it[1], desc])
        else:
            out.append(f)
    return out


def payload_print(wasm_tools, wasm, d):
    stripped = d + "/stripped.wasm"
    run(wasm_tools, "strip", "-a", wasm, "-o", stripped)
    mod = parse(run(wasm_tools, "print", stripped))[0]
    return "\n".join(show(f) for f in expand_imports(mod))


def custom_sections(wasm_tools, wasm):
    out = {}
    for line in run(wasm_tools, "objdump", wasm).splitlines():
        m = re.match(r'\s*custom "([^"]+)"\s*\|\s*(0x[0-9a-f]+)\s*-\s*(0x[0-9a-f]+)', line)
        if m:
            out[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16))
    data = open(wasm, "rb").read()
    return {k: data[a:b] for k, (a, b) in out.items()}


def main():
    wax, wasm_tools, lean_file = sys.argv[1:4]
    lean = open(lean_file).read()
    ok = True
    for fx, path, flags, features in FIXTURES:
        assert "all" not in features.split(",")
        exp_wax, exp_plain, exp_hex = (raw_def(lean, fx + k) for k in ("Wax", "Plain", "Hex"))
        unfold = strip_trivia(run(wax, *flags, "-i", "wat", "-f", "wat", "--unfold", path))
        desugared = strip_trivia(run(wax, *flags, "-i", "wat", "-f", "wat", "--unfold",
                                     "--desugar", path))
        checks = [("wax rendering", unfold == exp_wax), ("plain rendering", desugared == exp_plain)]
        with tempfile.TemporaryDirectory() as d:
            ref = d + "/ref.wasm"
            run(wax, *flags, "--validate", path, "-o", ref)
            run(wasm_tools, "validate", "--features", features, ref)
            checks.append(("bytes", open(ref, "rb").read().hex() == exp_hex))
            plain = d + "/plain.wat"
            open(plain, "w").write(exp_plain)
            reread = d + "/reread.wasm"
            run(wasm_tools, "parse", plain, "-o", reread)
            run(wasm_tools, "validate", "--features", features, reread)
            checks.append(("wasm-tools read-back payload",
                           payload_print(wasm_tools, reread, d) == payload_print(wasm_tools, ref, d)))
            ours = d + "/wax.wat"
            open(ours, "w").write(exp_wax)
            back = d + "/back.wasm"
            run(wax, *flags, "-i", "wat", "-f", "wasm", ours, "-o", back)
            checks.append(("wax read-back bytes", open(back, "rb").read().hex() == exp_hex))
            ref_cs, back_cs = custom_sections(wasm_tools, ref), custom_sections(wasm_tools, reread)
        for name, good in checks:
            print(f"{fx} {name} {'ok' if good else 'MISMATCH'}")
            ok &= good
        for name, payload in ref_cs.items():
            state = ("absent" if name not in back_cs else
                     "same" if back_cs[name] == payload else "differs")
            known = KNOWN_READER_DIFFERENCES.get((fx, name))
            if state == "differs" and known:
                print(f"{fx} custom {name} differs (known reader defect: {known})")
            else:
                print(f"{fx} custom {name} {state}")
                ok &= state != "differs"
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
