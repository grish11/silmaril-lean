"""Single-connection sqlite_lean fixtures. See COVERAGE.md for the profile boundaries."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys
import tempfile

# Python -I omits the script directory. Reuse the shell tests' oracle and schema.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


@dataclass
class Rows:
    columns: list
    values: list


@dataclass
class Error:
    sqlite: str
    lean: str


@dataclass
class Case:
    name: str
    # (SQL, observation): Rows, change count, Error, or None for a successful command.
    steps: list
    reopen: tuple
    sample: bool = True


def sample(*rows):
    return Rows(["id", "amount"], list(rows))


SCAN = check.SELECT_ROWS
BIG = 9007199254740993
ITEMS = "SELECT id, r, t, b FROM items ORDER BY id;"
TYPED = Rows(["id", "r", "t", "b"], [
    [1, 1.25, "It's; λ", b"\x00\xff\x80"],
    [2, None, "", b""],
    [3, -2.5, "NULL", None],
])
INDEXED = "SELECT id, amount FROM sample INDEXED BY by_amount WHERE amount=7 ORDER BY id;"

CASES = [
    Case("statement-abort", [
        ("BEGIN;", None),
        (f"INSERT INTO sample VALUES (1, {BIG});", 1),
        ("UPDATE sample SET amount=NULL WHERE id=404;", 0),
        ("UPDATE sample SET amount=NULL WHERE id=1;",
         Error("NOT NULL constraint failed: sample.amount", "notNull")),
        ("INSERT INTO sample VALUES (1, 0);",
         Error("UNIQUE constraint failed: sample.id", "duplicateRowid")),
        (SCAN, sample([1, BIG])),
        ("INSERT INTO sample VALUES (2, -4);", 1),
        ("COMMIT;", None),
        ("ROLLBACK;", Error("cannot rollback - no transaction is active", "noTransaction")),
        (SCAN, sample([1, BIG], [2, -4])),
    ], (SCAN, sample([1, BIG], [2, -4]))),

    Case("rollback-and-eof", [
        ("INSERT INTO sample VALUES (9, 7);", 1),
        ("INSERT INTO sample VALUES (4, -3);", 1),
        ("BEGIN;", None),
        ("UPDATE sample SET amount=-2 WHERE id=9;", 1),
        ("DELETE FROM sample WHERE id=4;", 1),
        ("SELECT * FROM sample WHERE id=9;", sample([9, -2])),
        ("ROLLBACK;", None),
        ("SELECT amount, id FROM sample ORDER BY id DESC LIMIT 1 OFFSET 1;",
         Rows(["amount", "id"], [[-3, 4]])),
        ("BEGIN;", None),
        ("DELETE FROM sample WHERE id=9;", 1),
        ("SELECT * FROM sample WHERE id=9;", sample()),
        # EOF with a pending deletion. The committed row must survive reopen.
    ], (SCAN, sample([4, -3], [9, 7]))),

    Case("savepoints", [
        ("SAVEPOINT a;", None),
        ("INSERT INTO sample VALUES (1, 5);", 1),
        ("SAVEPOINT b;", None),
        ("UPDATE sample SET amount=6 WHERE id=1;", 1),
        ("ROLLBACK TO b;", None),
        (SCAN, sample([1, 5])),
        ("DELETE FROM sample WHERE id=1;", 1),
        ("ROLLBACK TO b;", None),  # b is still live
        ("RELEASE b;", None),
        ("RELEASE a;", None),  # outermost release commits
        (SCAN, sample([1, 5])),
    ], (SCAN, sample([1, 5]))),

    Case("typed-ddl", [
        ("CREATE TABLE items(id INTEGER PRIMARY KEY, r REAL, t TEXT, b BLOB);", None),
        ("INSERT INTO items VALUES (1, 1.25, 'It''s; λ', X'00FF80');", 1),
        ("INSERT INTO items VALUES (2, NULL, '', X'');", 1),
        ("INSERT INTO items VALUES (3, -2.5, 'NULL', NULL);", 1),
        (ITEMS, TYPED),
        ("BEGIN;", None),
        ("DROP TABLE items;", None),
        ("ROLLBACK;", None),
        (ITEMS, TYPED),
    ], (ITEMS, TYPED), sample=False),

    Case("secondary-index", [
        ("CREATE INDEX by_amount ON sample(amount);", None),
        ("INSERT INTO sample VALUES (2, 7);", 1),
        ("INSERT INTO sample VALUES (1, 7);", 1),
        (INDEXED, sample([1, 7], [2, 7])),
        ("UPDATE sample SET amount=8 WHERE id=1;", 1),
        (INDEXED, sample([2, 7])),
        ("DELETE FROM sample WHERE id=2;", 1),
        (INDEXED, sample()),
    ], (INDEXED.replace("amount=7", "amount=8"), sample([1, 8]))),
]


def quote(value):
    """SQLite CLI -quote for the fixture values, including non-UTF-8 blobs."""
    if value is None:
        return "NULL"
    if isinstance(value, bytes):
        return "x'" + value.hex() + "'"
    if isinstance(value, str):
        return "'" + value.replace("'", "''") + "'"
    return str(value)


def sqlite_rows(rows):
    return ["%s\n" % ",".join(map(quote, row)) for row in [rows.columns, *rows.values]]


def oracle_script(native, db, case):
    sql = ["PRAGMA page_size=512;"]
    if case.sample:
        sql.append(check.SCHEMA + ";")
    stdout, stderr = [], []
    for statement, expected in case.steps:
        sql.append(statement)
        if isinstance(expected, Error):
            stderr.append(f"Error near line {len(sql)}: {expected.sqlite}\n")
        elif isinstance(expected, Rows):
            stdout.extend(sqlite_rows(expected))
        elif expected is not None:
            sql.append("SELECT changes();")
            stdout.extend(sqlite_rows(Rows(["changes()"], [[expected]])))
    result = native("-batch", "-quote", "-header", db, stdin="\n".join(sql) + "\n")
    assert result.returncode == int(bool(stderr)), (case.name, result)
    assert result.stderr == "".join(stderr), (case.name, result.stderr, stderr)
    assert result.stdout == "".join(stdout), (case.name, result.stdout, stdout)


def oracle_reopen(native, db, case):
    sql, rows = case.reopen
    result = native("-readonly", "-quote", "-header", db, "PRAGMA integrity_check; " + sql)
    expected = "'integrity_check'\n'ok'\n" + "".join(sqlite_rows(rows))
    assert check.successful(result) == expected, (case.name, result, expected)


def check_reader(native, db, case):
    # Reuse the packed-image assertions on databases left by the SQL scripts.
    rows = case.reopen[1].values
    before = check.check_image(native, db, rows)
    key = rows[0][0]
    seek = f"SELECT amount FROM sample WHERE id={key} ORDER BY id DESC LIMIT 1"
    assert check.check_select(native, db, seek + ";", ["amount"]) == [[rows[0][1]]]
    assert check.check_select(native, db, seek + " OFFSET 1;", ["amount"]) == []
    assert db.read_bytes() == before, case.name


def file_session(db, steps):
    result = check.run(check.SHELL, "session", db,
                       stdin="".join(sql + "\n" for sql, _ in steps))
    errors = any(isinstance(obs, Error) for _, obs in steps)
    assert result.returncode == int(errors), result
    assert result.stderr == ("sqlite_lean: session completed with errors\n" if errors else ""), result
    lines = result.stdout.splitlines()
    assert len(lines) == len(steps), result
    for line, (sql, obs) in zip(lines, steps):
        if isinstance(obs, Rows):
            kind, detail = "rows", {"columns": obs.columns, "rows": obs.values}
        elif isinstance(obs, Error):
            kind, detail = "error", "Silmaril.Formats.Sqlite.WriteProfile.Error." + obs.lean
        elif obs is None:
            kind, detail = "ok", "transaction"
        else:
            kind, detail = "changed", str(obs)
        expected = {"kind": kind, "detail": detail, "sql": sql}
        # Python equality alone would accept True and 1.0 for an integer 1.
        assert json.dumps(json.loads(line), sort_keys=True) == json.dumps(expected, sort_keys=True), (
            sql, line, expected)


FILE_CASES = {"statement-abort", "rollback-and-eof"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shell", type=Path, default=check.SHELL)
    parser.add_argument("--profile", choices=["reader", "file"], default="reader")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O to enable the assertions")
    check.SHELL = args.shell.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        native = check.oracle(directory)
        version = check.successful(native(":memory:", "SELECT sqlite_version(), sqlite_source_id();"))
        assert version == f"3.54.1|{SOURCE_ID}\n", version
        print(f"Oracle {version.strip()}\nLean {check.SHELL} ({args.profile})")
        for case in CASES:
            db = directory / f"oracle-{case.name}.db"
            oracle_script(native, db, case)
            oracle_reopen(native, db, case)
            print(f"ORACLE {case.name} script and reopen")
            if case.name in FILE_CASES:
                check_reader(native, db, case)
                print(f"PASS reader {case.name} committed rows and rowid lookup")
            if args.profile == "file" and case.name in FILE_CASES:
                lean_db = directory / f"lean-{case.name}.db"
                file_session(lean_db, case.steps)
                oracle_reopen(native, lean_db, case)
                check_reader(native, lean_db, case)
                file_session(lean_db, [case.reopen])
                print(f"PASS file {case.name} script and reopen")
            else:
                print(f"GAP {args.profile} session {case.name}")


if __name__ == "__main__":
    main()
