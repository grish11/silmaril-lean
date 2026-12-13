"""Compare Lean numeric operators to parameterized SQLite expressions."""
import sqlite3
import struct
import subprocess
import tempfile
from pathlib import Path


def encode(x):
    if x is None:
        return "null"
    if isinstance(x, int):
        return f"i{x}"
    return f"r{int.from_bytes(struct.pack('>d', x), 'big')}"


def literal(x):
    if x is None:
        return "none"
    if isinstance(x, int):
        return f"some (.integer ({x}))"
    return f"(Real.ofBits {encode(x)[1:]}).map Number.real"


values = [
    None, -(2**63), 2**63 - 1, 2**53 + 1, -7, -1, 0, 1, 3,
    float("-inf"), -1e308, -3.7, -0.0, 0.0, 5e-324, 0.75, 2.5,
    float(2**63), 1e308, float("inf"),
]
program = """module
import Silmaril.Prelude.SQLite.Number.Defs
meta import Silmaril.Prelude.SQLite.Number.Defs
open Silmaril.SQLite
def showResult : Number? → String
  | none => "null"
  | some (.integer i) => "i" ++ toString i.toInt
  | some (.real r) => "r" ++ toString r.bits

#eval do
  let values : List Number? := [VALUES]
  for a in values do
    IO.println (showResult (-a))
    for b in values do
      for v in [a+b, a-b, a*b, a/b, a%b] do
        IO.println (showResult v)
""".replace("VALUES", ", ".join(map(literal, values)))

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "Arithmetic.lean"
    path.write_text(program)
    result = subprocess.run(["lean", str(path)], text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout)

db = sqlite3.connect(":memory:")
rows = iter(result.stdout.splitlines())


def check(sql, args):
    expected = encode(db.execute(sql, args).fetchone()[0])
    actual = next(rows)
    if actual != expected:
        raise SystemExit(f"{sql} {args} returned {actual}, expected {expected}")


for a in values:
    check("select -?", (a,))
    for b in values:
        for op in "+-*/%":
            check(f"select ? {op} ?", (a, b))

if next(rows, None) is not None:
    raise SystemExit("Unexpected extra Lean output")
print(f"{len(values) + 5 * len(values)**2} comparisons passed with SQLite {sqlite3.sqlite_version}")
