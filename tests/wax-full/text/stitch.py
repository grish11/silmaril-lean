#!/usr/bin/env python3
"""Stitched conditional output against independently specialized modules.

Usage: stitch.py WAX WASM_TOOLS CANDIDATE

For each fixture in `tests/wax-full/text/cond/owner/` (all of whose conditions are
boolean variables) this compares, for every full assignment `rho` of its variables:

- `R_D`: the reference `WAX` (release v0.3.0) compiled with `-D rho`, plain WAT;
- `R_S`: the reference's guarded Wax WAT (no `-D`) with every `(@if …)` resolved under
  `rho` by `resolve` below, and Wax's type aliases expanded (`expand_aliases`), as
  `--desugar` does;
- `C_D` and `C_S`: the same for `CANDIDATE`.

Each text is normalized by `WASM_TOOLS parse` then `WASM_TOOLS print`, so folding and
layout do not count; instructions, types and field order do.

Checks, each failing the run:
1. **Verdicts.** Without `-D`, the candidate accepts where the reference accepts and
   rejects where it rejects. The exceptions are fixtures in `EXPECT_UNSUPPORTED`, where
   the reference must accept and the candidate must exit with exactly the listed
   `unsupported` line. Another failure, a crash or an acceptance fails the run, so a
   fixture that becomes supported must leave the list and meet check 3.
   `EXPECT_GAP` lists the differential gaps the other way: the reference rejects and the
   candidate must exit with exactly the listed `unsupported` line.
2. **Per configuration.** With `-D rho`, the verdicts agree, and `C_D == R_D`.
3. **Stitched selection.** Where both accept without `-D`, `C_S == R_S` for every
   `rho`. Passing target validation alone does not show this: a stitched module can
   validate in every configuration with a different branch's declaration selected.
4. **Commutation of the reference.** `R_S == R_D`, except for the pairs listed in
   `REFERENCE_NONCOMMUTING` with the reason upstream's stitched output differs from its
   own specialized compile. A listed pair that commutes is stale and fails too.
5. **Resource limits** (`LIMITS`): the reference accepts, with its truncation warning
   exactly where expected; the candidate gives exactly its resource-exit line, or, for
   the 13-input conjunction, accepts with the reference's stitched output.
"""
import itertools
import os
import re
import subprocess
import sys
import tempfile

DIR = "tests/wax-full/text/cond/owner/"

# fixture -> its boolean variables
FIXTURES = {
    "height.wax": ["a"],
    "siblings.wax": ["p"],
    "separate.wax": ["p"],
    "inconsistent.wax": ["p"],
    "inner.wax": ["p", "q"],
    "subtype.wax": ["p"],
    "interchangeable.wax": ["a"],
    "reorder.wax": ["a", "b"],
    "segments.wax": ["p"],
    "fn_sig.wax": ["p"],
    "glob.wax": ["p"],
    "alias_narrow.wax": ["portable_int"],
    "ty2.wax": ["p"],
    "imp.wax": ["p"],
    "import_branch.wax": ["p"],
}

# fixture -> the candidate's exact diagnostic line without `-D` (the reference accepts).
EXPECT_UNSUPPORTED = {
    # Statement branches leaving different stack heights (`x;` vs `3;` under correlated
    # guards): not lowered by the combined lowering.
    "height.wax": (
        'unsupported (module): 26-41: not lowered yet: the branches of a conditional statement leave stacks of different heights (module lane)'),
    # Owner-run selection is not implemented (#8128, #8133).
    "siblings.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a configuration of "
        "the conditionals: function 1: type mismatch) after each configuration type-checked on its own; "
        "owner-run selection is not implemented, so this is not decided (module lane)"),
    "separate.wax": (
        'unsupported (module): combined conditional lowering failed after each configuration type-checked: 83-125: type mismatch (module lane)'),
    "inconsistent.wax": (
        'unsupported (module): combined conditional lowering failed after each configuration type-checked: 80-122: type mismatch (module lane)'),
    "inner.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a configuration of "
        "the conditionals: function 1: type mismatch) after each configuration type-checked on its own; "
        "owner-run selection is not implemented, so this is not decided (module lane)"),
    "subtype.wax": (
        "unsupported (module): a name is declared in several conditional branches, and the declaration each use selects may differ from upstream's owner runs; owner-run selection is not implemented (module lane)"),
    # An import in a branch is not shadowed by the branch scope: the combined output
    # validates, but differs from the configuration's own lowering (`anyref` for `eqref`).
    "import_branch.wax": (
        "unsupported (module): the combined output, resolved in a configuration, differs from that "
        "configuration's own lowering; owner-run selection is not implemented (module lane)"),
}

# fixture -> the candidate's exact diagnostic line without `-D`, where the reference
# rejects: differential gaps. Every configuration type-checks on its own; upstream's
# rejection comes from its stitched output, and the candidate's combined output is not
# known to be the same stitching, so it does not reject.
EXPECT_GAP = {
    "fn_sig.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a configuration of "
        "the conditionals: function 1: type mismatch) after each configuration type-checked on its own; "
        "owner-run selection is not implemented, so this is not decided (module lane)"),
    "glob.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a configuration of "
        "the conditionals: function 0: type mismatch) after each configuration type-checked on its own; "
        "owner-run selection is not implemented, so this is not decided (module lane)"),
}

# (fixture, rho as "v=0,w=1") -> why the reference's stitched output, resolved under rho,
# differs from its own `-D rho` compile.
REFERENCE_NONCOMMUTING = {
}


def run(*args, stdin=None):
    return subprocess.run(args, capture_output=True, text=True, input=stdin)


def strip_comments(text):
    return "\n".join(l for l in text.splitlines() if not l.lstrip().startswith(";;"))


TOKEN = re.compile(r'\s+|;;[^\n]*|\(|\)|"(?:[^"\\]|\\.)*"|[^\s()";]+')


def parse(text):
    """S-expressions: lists for parenthesized nodes, strings for atoms."""
    stack = [[]]
    for m in TOKEN.finditer(text):
        t = m.group(0)
        if t.isspace() or t.startswith(";;"):
            continue
        if t == "(":
            stack.append([])
        elif t == ")":
            node = stack.pop()
            stack[-1].append(node)
        else:
            stack[-1].append(t)
    assert len(stack) == 1, "unbalanced parentheses"
    return stack[0]


def cond_value(c, rho):
    if isinstance(c, str):
        assert c.startswith("$"), c
        return rho[c[1:]]
    op, *args = c
    if op == "not":
        return not cond_value(args[0], rho)
    if op == "and":
        return all(cond_value(a, rho) for a in args)
    if op == "or":
        return any(cond_value(a, rho) for a in args)
    raise ValueError(f"condition {c!r} is not boolean")


def resolve(nodes, rho):
    """Replace each `(@if c (@then …) (@else …))` by the selected branch's contents,
    spliced into the enclosing list."""
    out = []
    for n in nodes:
        if isinstance(n, list) and n and n[0] == "@if":
            branches = {b[0]: b[1:] for b in n[2:]}
            taken = branches.get("@then" if cond_value(n[1], rho) else "@else", [])
            out.extend(resolve(taken, rho))
        elif isinstance(n, list):
            out.append(resolve(n, rho))
        else:
            out.append(n)
    return out


def expand_aliases(nodes):
    """Wax's type aliases, as `--desugar` removes them: drop each top-level definition
    `(@type $n T)` and replace each use `(@type $n)` by `T`."""
    defs = {n[1]: n[2] for n in nodes if isinstance(n, list) and len(n) == 3 and n[0] == "@type"}

    def sub(n):
        if isinstance(n, list) and len(n) == 2 and n[0] == "@type":
            return sub(defs[n[1]])
        return [sub(x) for x in n] if isinstance(n, list) else n
    return [sub(n) for n in nodes
            if not (isinstance(n, list) and len(n) == 3 and n[0] == "@type")]


def stitched(text, rho):
    """A guarded Wax WAT module resolved under `rho`, as plain WAT."""
    return show(expand_aliases(resolve(parse(strip_comments(text)), rho)))


def show(nodes):
    return " ".join(f"({show(n)})" if isinstance(n, list) else n for n in nodes)


def normalize(wasm_tools, text, d):
    """`wasm-tools print` of `wasm-tools parse` of `text`, or None if it does not parse."""
    src, wasm = d + "/n.wat", d + "/n.wasm"
    with open(src, "w") as f:
        f.write(text if text.strip() else "(module)")
    if run(wasm_tools, "parse", src, "-o", wasm).returncode != 0:
        return None
    r = run(wasm_tools, "print", wasm)
    return r.stdout if r.returncode == 0 else None


def compile_wat(exe, path, args, d, name):
    out = f"{d}/{name}.wat"
    r = run(exe, path, *args, "-o", out)
    text = open(out).read() if r.returncode == 0 and os.path.isfile(out) else None
    return r, text


def first_line(r):
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[0] if lines else ""


# Resource limits. (name, source, reference warning or None, candidate's exact line or None
# where it must accept, assignments compared where both accept). The reference accepts
# all three: 13 independent guards past its 4096 runs with a truncation warning, a
# 19-input conjunction (two runs) silently. The candidate's region-combination budget
# (262144) and outcome cap (4096) are explicit resource exits, not upstream's run count:
# the 13-input conjunction (8192 combinations, two outcomes) is explored and accepted.
TRUNCATED = "Too many conditional configurations (over 4096); coverage was truncated."


def conj(n):
    vs = ", ".join(f"a{i}" for i in range(n))
    return f"#[if(all({vs}))] {{ fn f() -> i32 {{ 1; }} }}\n"


LIMITS = [
    ("independent13", "".join(f"#[if(a{i})] {{ fn f{i}() {{}} }}\n" for i in range(13)), TRUNCATED,
     "unsupported (module): more than 4096 distinct guard outcomes (4097 found before stopping); "
     "not explored (resource exit, module lane)", []),
    ("conjunction19", conj(19), None,
     "unsupported (module): 524288 region combinations exceed the enumeration budget of 262144 "
     "(resource exit, module lane)", []),
    ("conjunction13", conj(13), None, None,
     [{f"a{i}": True for i in range(13)}, {f"a{i}": i != 5 for i in range(13)}]),
]


def limits(wax, wasm_tools, cand, fail):
    for name, src, warning, want, rhos in LIMITS:
        with tempfile.TemporaryDirectory() as d:
            path = f"{d}/{name}.wax"
            with open(path, "w") as f:
                f.write(src)
            rr, r_w = compile_wat(wax, path, ["-f", "wat", "--unfold"], d, "rw")
            cr, c_w = compile_wat(cand, path, ["-f", "wat"], d, "cw")
            warned = TRUNCATED in rr.stdout + rr.stderr
            if rr.returncode != 0:
                fail(f"{name}: the reference rejects: {first_line(rr)}")
            elif warned != (warning is not None):
                fail(f"{name}: reference truncation warning {'present' if warned else 'absent'}, "
                     f"expected {'present' if warning else 'absent'}")
            elif want is not None:
                if cr.returncode == 0 or first_line(cr) != want:
                    fail(f"{name}: expected exactly {want!r}, got exit {cr.returncode}: {first_line(cr)!r}")
                else:
                    print(f"{name}: reference accepts ({'warns' if warned else 'no warning'}); "
                          "candidate resource exit (expected)")
            elif cr.returncode != 0:
                fail(f"{name}: the candidate rejects: {first_line(cr)!r}")
            else:
                for rho in rhos:
                    n_r = normalize(wasm_tools, stitched(r_w, rho), d)
                    n_c = normalize(wasm_tools, stitched(c_w, rho), d)
                    if n_r is None or n_r != n_c:
                        fail(f"{name}: stitched outputs differ under {rho}")
                print(f"{name}: both accept; stitched outputs agree under {len(rhos)} assignments")


def main():
    wax, wasm_tools, cand = sys.argv[1:4]
    ok = True

    def fail(msg):
        nonlocal ok
        ok = False
        print("FAIL " + msg)

    seen_noncommuting = set()
    for fx, vars_ in FIXTURES.items():
        path = DIR + fx
        with tempfile.TemporaryDirectory() as d:
            rr, r_w = compile_wat(wax, path, ["-f", "wat", "--unfold"], d, "rw")
            cr, c_w = compile_wat(cand, path, ["-f", "wat"], d, "cw")
            if cr.returncode < 0:
                fail(f"{fx}: candidate crashed (signal {-cr.returncode})")
                continue
            if fx in EXPECT_GAP:
                want, got = EXPECT_GAP[fx], first_line(cr)
                if rr.returncode == 0:
                    fail(f"{fx}: listed as a gap, but the reference accepts")
                elif cr.returncode <= 0 or got != want:
                    fail(f"{fx}: expected exactly {want!r}, got exit {cr.returncode}: {got!r}")
                else:
                    print(f"{fx}: reference rejects; candidate unsupported (known gap)")
                c_w = None
            elif fx in EXPECT_UNSUPPORTED:
                want = EXPECT_UNSUPPORTED[fx]
                got = first_line(cr)
                if rr.returncode != 0:
                    fail(f"{fx}: listed unsupported, but the reference rejects: {first_line(rr)}")
                elif cr.returncode == 0:
                    fail(f"{fx}: listed unsupported, but the candidate accepts; remove it from "
                         "EXPECT_UNSUPPORTED so that its stitched output is compared")
                elif got != want:
                    fail(f"{fx}: expected exactly {want!r}, got {got!r}")
                else:
                    print(f"{fx}: reference accepts; candidate unsupported (expected)")
                c_w = None
            elif (rr.returncode == 0) != (cr.returncode == 0):
                fail(f"{fx}: verdicts differ without -D: reference {rr.returncode} "
                     f"({first_line(rr)}), candidate {cr.returncode} ({first_line(cr)})")
                continue
            else:
                print(f"{fx}: verdicts agree without -D ({'accept' if rr.returncode == 0 else 'reject'})")
            for bits in itertools.product([False, True], repeat=len(vars_)):
                rho = dict(zip(vars_, bits))
                key = ",".join(f"{v}={int(b)}" for v, b in rho.items())
                defs = [x for v, b in rho.items() for x in ("-D", f"{v}={'true' if b else 'false'}")]
                rdr, r_d = compile_wat(wax, path, [*defs, "-f", "wat", "--desugar"], d, "rd")
                cdr, c_d = compile_wat(cand, path, [*defs, "-f", "wat", "--desugar"], d, "cd")
                if (rdr.returncode == 0) != (cdr.returncode == 0):
                    fail(f"{fx} [{key}]: -D verdicts differ: reference {first_line(rdr)!r}, "
                         f"candidate {first_line(cdr)!r}")
                    continue
                if rdr.returncode != 0:
                    print(f"{fx} [{key}]: both reject")
                    continue
                n_rd, n_cd = normalize(wasm_tools, r_d, d), normalize(wasm_tools, c_d, d)
                if n_rd is None or n_rd != n_cd:
                    fail(f"{fx} [{key}]: candidate -D output differs from the reference's")
                if r_w is None:
                    print(f"{fx} [{key}]: -D outputs agree")
                    continue
                n_rs = normalize(wasm_tools, stitched(r_w, rho), d)
                commutes = n_rs == n_rd
                if (fx, key) in REFERENCE_NONCOMMUTING:
                    seen_noncommuting.add((fx, key))
                    if commutes:
                        fail(f"{fx} [{key}]: listed as not commuting, but it does (stale entry)")
                    else:
                        print(f"{fx} [{key}]: reference does not commute (known: "
                              f"{REFERENCE_NONCOMMUTING[(fx, key)]})")
                elif commutes:
                    print(f"{fx} [{key}]: reference commutes")
                else:
                    fail(f"{fx} [{key}]: the reference's stitched output resolved under {key} "
                         "differs from its -D compile; list it in REFERENCE_NONCOMMUTING with a reason")
                if c_w is not None:
                    n_cs = normalize(wasm_tools, stitched(c_w, rho), d)
                    if n_cs is None or n_cs != n_rs:
                        fail(f"{fx} [{key}]: candidate's stitched output resolved under {key} "
                             "differs from the reference's (valid but different selection?)")
                    else:
                        print(f"{fx} [{key}]: stitched outputs agree; -D outputs agree")
                else:
                    print(f"{fx} [{key}]: -D outputs agree")
    limits(wax, wasm_tools, cand, fail)
    for k in set(REFERENCE_NONCOMMUTING) - seen_noncommuting:
        fail(f"{k}: REFERENCE_NONCOMMUTING entry not exercised")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
