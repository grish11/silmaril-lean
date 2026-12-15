#!/usr/bin/env python3
"""Print the Lean slot catalogue from the five pinned SQLite amalgamations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile

# SHA-256 of the official zip and SHA3-256 of sqlite3.c from the release log.
PINS = {
    "3500400": (
        "1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032",
        "9145255e83da6529e70121ee4d7a4c88fe83ca4511da0c9ed13d10842df36782",
    ),
    "3510300": (
        "acb1e6f5d832484bf6d32b681e858c38add8b2acdfd42ac5df24b8afb46552b4",
        "32d5424f97e0a7fc5ed2f6335afbb58be4e0298bd7117a34e39d345ff13d859e",
    ),
    "3530000": (
        "bf3733d7c71b3ab0f6fd8a9ea0052ad87fa037d94333e14ce09878ba3492c3b0",
        "bb317fbbd2b3bc53233ddd5894bf4d2dc6f533445f350d4235dbcc86f65af4ec",
    ),
    "3530400": (
        "1e71ddf93849c6a6ecf58b827c0692073d2dd7ee40196158068f7b29f422e87d",
        "67f423e9ebbbdc473cbc4772c872ee6b89f31fde4ed0279a5c25d5f65c043a16",
    ),
    "3540100": (
        "0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9",
        "e2b869d3003b33c942b7dd7063604fbc53553e1b66609570df39b9b7b558ee81",
    ),
}


def declarations(source):
    # The amalgamation trims trailing blanks when embedding the header.
    start = source.index(b"struct sqlite3_api_routines {")
    entry = source.index(b"typedef int (*sqlite3_loadext_entry)(", start)
    end = source.index(b"\n);", entry) + 3
    return [line.rstrip() for line in source[start:end].splitlines()]


def unpack(version, work, archives):
    stem = f"sqlite-amalgamation-{version}"
    path = (archives or work) / (stem + ".zip")
    if archives is None:
        year = 2025 if version == "3500400" else 2026
        subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", str(path),
                        f"https://sqlite.org/{year}/{path.name}"], check=True)
    zip_hash, c_hash = PINS[version]
    if hashlib.sha256(path.read_bytes()).hexdigest() != zip_hash:
        raise ValueError(f"wrong archive: {path}")
    dest = work / version
    dest.mkdir()
    with ZipFile(path) as z:
        amalgamation = z.read(stem + "/sqlite3.c")
        if hashlib.sha3_256(amalgamation).hexdigest() != c_hash:
            raise ValueError(f"wrong sqlite3.c: {path}")
        for name in ("sqlite3.h", "sqlite3ext.h"):
            (dest / name).write_bytes(z.read(stem + "/" + name))
    header = dest / "sqlite3ext.h"
    if declarations(header.read_bytes()) != declarations(amalgamation):
        raise ValueError(f"embedded extension declarations differ: {path}")
    return header


def signature(node):
    # Clang adjusts this array parameter to a pointer on the stock target.
    ty = node["type"]["qualType"].replace("struct __va_list_tag *", "va_list")
    result, params = ty.split("(*)(", 1)
    if not params.endswith(")"):
        raise ValueError(ty)
    params = params[:-1]
    # Commas inside nested callback prototypes stay inside their C type.
    args = []
    start = depth = 0
    for i, c in enumerate(params + ","):
        depth += (c == "(") - (c == ")")
        if c == "," and depth == 0:
            args.append(params[start:i].strip())
            start = i + 1
    variadic = args[-1] == "..."
    if variadic:
        args.pop()
    if args == ["void"]:
        args = []
    return f'⟨{json.dumps(result.strip())}, {json.dumps(args)}, {str(variadic).lower()}⟩'


def parse(header):
    ast = subprocess.check_output([
        "clang", "-x", "c", "-DSQLITE_THREADSAFE=1", "-Werror", "-fsyntax-only",
        "-Xclang", "-ast-dump=json", str(header),
    ])
    decls = json.loads(ast)["inner"]
    table, = (d for d in decls if d.get("name") == "sqlite3_api_routines"
              and d.get("completeDefinition"))
    entry, = (d for d in decls if d.get("name") == "sqlite3_loadext_entry")
    if any(d["kind"] != "FieldDecl" for d in table["inner"]):
        raise ValueError("expected only named fields in the extension table")
    slots = [(d["name"], signature(d)) for d in table["inner"]]
    # The stock preprocessor erases these annotations.
    marked = re.findall(r"\(SQLITE_CDECL\*(\w+)\)", header.read_text())
    return slots, signature(entry), marked


def emit_slots(name, slots):
    print(f"def {name} : List Slot :=")
    lines = [f'⟨"{field}", {sig}⟩' for field, sig in slots]
    print("  [" + ",\n   ".join(lines) + "]")


def generate(work, archives):
    headers = {v: unpack(v, work, archives) for v in PINS}
    if headers["3530000"].read_bytes() != headers["3530400"].read_bytes():
        raise ValueError("different 3.53 extension headers")
    parsed = {v: parse(header) for v, header in headers.items()}
    latest, entry, marked = parsed["3540100"]
    for v, (slots, prototype, annotations) in parsed.items():
        if prototype != entry or (v != "3540100" and annotations):
            raise ValueError(f"{v}: changed entry point or unexpected annotations")
        if slots != latest[:len(slots)]:
            raise ValueError(f"{v}: changed stock prefix")
        # Use the full AST inventory to check the Lean assertions and derive
        # one independent negative compiler test for each missing member.
        for name, fields in (("present", slots), ("absent", latest[len(slots):])):
            (work / v / name).write_text("".join(field + "\n" for field, _ in fields))
    base = parsed["3500400"][0]
    middle = parsed["3510300"][0]
    old = parsed["3530400"][0]
    if parsed["3530000"][0] != old or not len(base) < len(middle) < len(old) < len(latest):
        raise ValueError("unexpected extension table boundaries")
    print("""module

public import Silmaril.Formats.Sqlite.ExtensionABI.Signature.Defs

/-! Generated by scripts/sqlite-extension-declarations.py from sqlite3ext.h. -/

@[expose] public section
namespace Silmaril.SqliteABI.ExtensionABI

namespace Stable

/-- Stock entry-point prototype shared by the five pinned releases. -/
def loadext : Signature := """ + entry)
    print("\n/-- Ordered stock prefix shared by the five pinned releases. -/")
    emit_slots("slots", base)
    print("\nend Stable\n\nnamespace V35103\n")
    print("/-- The header marks these slots as version 3.51.0 and later. -/")
    emit_slots("additions", middle[len(base):])
    print("\nend V35103\n\nnamespace V35304\n")
    print("/-- The header marks these slots as version 3.52.0 and later. -/")
    emit_slots("additions", old[len(middle):])
    print("\nend V35304\n\nnamespace V35401\n")
    print("/-- The header marks these slots as version 3.54.0 and later. -/")
    emit_slots("additions", latest[len(old):])
    print("\n/-- Explicit SQLITE_CDECL annotations in this header. -/")
    print("def cdecl : List String :=\n  " + json.dumps(marked))
    print("\nend V35401\nend Silmaril.SqliteABI.ExtensionABI")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="read local official zip files")
    parser.add_argument("--work", type=Path, help="retain headers and field lists here for probes")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        generate(args.work or Path(tmp), args.archives)
