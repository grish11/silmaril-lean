"""Compare ordered Lean members with complete Clang layouts, including union arms."""

import re
import sys
from pathlib import Path


def expected(unit):
    # Each direct member produces one offsetof assertion in declaration order.
    result = {}
    for ty, member in re.findall(
        r"^_Static_assert\(offsetof\((.+), (\w+)\) ==", unit.read_text(), re.M
    ):
        if ty == "__typeof__(((FuncDef *)0)->u)":
            ty = "union FuncDef.u"
        elif not ty.startswith(("struct ", "union ")):
            ty = "struct " + ty
        result.setdefault(ty, []).append(member)
    return result


def records(path, wanted=None):
    result = {}
    for block in path.read_text().split("*** Dumping AST Record Layout\n")[1:]:
        head, *rows = block.strip().splitlines()
        name = head.split(" | ", 1)[1]
        if name.startswith("union FuncDef::(unnamed at "):
            name = "union FuncDef.u"
        if name in ("struct __NSConstantString_tag", "struct __va_list_tag"):
            continue
        if wanted is not None and name not in wanted:
            continue
        if name in result or "[sizeof=" not in rows[-1]:
            raise SystemExit(f"Duplicate or incomplete Clang layout for {name}")
        members = []
        for row in rows[:-1]:
            field = row.split(" | ", 1)[1]
            # Two spaces introduce a direct member. Deeper rows repeat
            # children of by-value records, which have their own layouts.
            if field.startswith("    "):
                continue
            if not field.startswith("  "):
                raise SystemExit(f"Unexpected Clang member row for {name}")
            members.append(field.split()[-1])
        result[name] = members
    return result


def compare(root, unit, count):
    model = expected(root / f"{unit}.c")
    if len(model) != count:
        raise SystemExit(f"Expected {count} Lean records in {unit}")
    # sqlite3.h is checked in full. sqlite3.c has many other private records.
    actual = records(root / f"{unit}.layouts", None if unit == "header" else model)
    for name in sorted(actual.keys() | model.keys()):
        if actual.get(name) != model.get(name):
            raise SystemExit(f"{name}: Lean {model.get(name)}, Clang {actual.get(name)}")
    print(f"{unit}: Clang matched {count} records and {sum(map(len, model.values()))} ordered members")
    return model


def main(root):
    compare(root, "header", 23)
    p4 = "union p4union"
    stock = compare(root, "internal", 12)[p4]
    hints = records(root / "hints.layouts", {p4})[p4]
    if hints == stock or hints.count("pExpr") != 1 or [x for x in hints if x != "pExpr"] != stock:
        raise SystemExit("Expected exactly one extra pExpr arm with cursor hints")
    print("Detected the extra pExpr arm despite unchanged union size")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
