"""Compare keyed writes in native sessions and the pinned sqlite3 process."""
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import oracle
from check_file import header, session, stamp, verify
from check_matrix import Case, Error, Rows, oracle_reopen, oracle_script, session as events


MIN, MAX = -2**63, 2**63 - 1
BAG = "SELECT oid, v FROM bag ORDER BY _rowid_;"
ITEMS = "SELECT _rowid_, Id, data FROM items ORDER BY oid DESC;"
BAG_ROWS = Rows(["rowid", "v"], [[-1, "next"], [MAX, "first"]])
ITEM_ROWS = Rows(["Id", "Id", "data"], [[0, 0, b""], [MIN, MIN, b"\x00\xff"]])
READS = [(BAG, BAG_ROWS), (ITEMS, ITEM_ROWS)]

WRITES = Case("rowid-writes", [
    ("SAVEPOINT batch;", "transaction"),
    ("CREATE TABLE bag(v ANY NOT NULL) STRICT;", "schema"),
    ("CREATE TABLE items(data BLOB, Id INTEGER PRIMARY KEY NOT NULL) STRICT;", "schema"),
    ("INSERT INTO bag(v, _RoWiD_) VALUES ('first',-2), ('next',NULL);", 2),
    ("INSERT INTO items(Id, data, oid) VALUES (90,X'00FF',-2), (91,X'',0);", 2),
    ("SAVEPOINT move;", "transaction"),
    ("UPDATE bag SET rowid=5 WHERE oid=-2;", 1),
    ("UPDATE items SET oid=5 WHERE Id=-2;", 1),
    ("UPDATE items SET Id=0 WHERE _rowid_=5;", Error("UNIQUE constraint failed: items.Id")),
    (BAG, Rows(["rowid", "v"], [[-1, "next"], [5, "first"]])),
    (ITEMS, Rows(ITEM_ROWS.columns, [[5, 5, b"\x00\xff"], [0, 0, b""]])),
    ("ROLLBACK TO move;", "transaction"),
    (f'UPDATE bag SET "OID"={MAX} WHERE rowid=-2;', 1),
    (f"UPDATE items SET Id={MIN} WHERE oid=-2;", 1),
    ("UPDATE items SET _rowid_=0 WHERE Id=0;", 1),
    ("RELEASE batch;", "transaction"),
    *READS,
], READS[0], sample=False)

UNCHANGED = Case("rowid-no-publication", [
    ("BEGIN;", "transaction"),
    ("UPDATE bag SET rowid=NULL WHERE oid=4;", 0),
    ("UPDATE items SET Id=0 WHERE _rowid_=4;", 0),
    ("UPDATE items SET Id=NULL WHERE rowid=0;", Error("datatype mismatch")),
    ("UPDATE bag SET oid=1.5 WHERE _rowid_=-1;", Error("datatype mismatch")),
    (f"UPDATE bag SET rowid={MAX} WHERE rowid=-1;", Error("UNIQUE constraint failed: bag.rowid")),
    ("INSERT INTO bag(rowid,v) VALUES (3,4),(-1,5);", Error("UNIQUE constraint failed: bag.rowid")),
    ("INSERT INTO bag(oid,v) VALUES (-1,NULL);", Error("NOT NULL constraint failed: bag.v")),
    ("COMMIT;", "transaction"),
    *READS,
    ("BEGIN;", "transaction"),
    ("DELETE FROM bag WHERE _rowid_=-1;", 1),
    ("UPDATE items SET oid=7 WHERE Id=0;", 1),
    ("SELECT Id FROM items WHERE rowid=7;", Rows(["Id"], [[7]])),
    # EOF discards both pending edits.
], READS[1], sample=False)


def compare(native, directory):
    work = directory / "memory"
    work.mkdir()
    both = Case("rowid-memory", WRITES.steps + UNCHANGED.steps, READS[0], sample=False)
    ordinary_read = (BAG, Rows(["rowid", "v"], [[4, "keep"]]))
    ordinary = Case("ordinary-rowid", [
        ("CREATE TABLE bag(v);", "schema"),
        ("INSERT INTO bag(rowid, v) VALUES ('0003','keep');", 1),
        ("UPDATE bag SET oid=4.0 WHERE _rowid_=3;", 1),
        ordinary_read,
    ], ordinary_read, sample=False)
    for case in (both, ordinary):
        oracle_script(native, ":memory:", case)
        assert not events(":memory:", case.steps, work)

    stock, lean = directory / "stock.db", directory / "lean.db"
    for case in (WRITES, UNCHANGED):
        oracle_script(native, stock, case)
        assert not events(lean, case.steps, directory, packed=True)
        if case is WRITES:
            assert header(lean) == (1, 2)
            before = stamp(lean)
        # Independent CLI processes check both tables and integrity on each
        # image. A fresh native session must also recover both committed keys.
        for db in (stock, lean):
            for fixture in (WRITES, UNCHANGED):
                oracle_reopen(native, db, fixture)
        assert not events(lean, READS, directory, packed=True)
        assert stamp(lean) == before

    # Moving the largest key on reopen must free it and change the next
    # automatic allocation. Each autocommit write publishes exactly once.
    moved = (BAG, Rows(["rowid", "v"], [[-1, "next"], [7, "first"], [8, "auto"]]))
    again = Case("rowid-reopen", [
        (f"UPDATE bag SET _rowid_=7 WHERE rowid={MAX};", 1),
        ("INSERT INTO bag VALUES ('auto');", 1),
        moved,
    ], moved, sample=False)
    oracle_script(native, stock, again)
    assert not events(lean, again.steps, directory, packed=True)
    assert header(lean) == (3, 2)
    oracle_reopen(native, lean, again)
    assert not events(lean, [moved, READS[1]], directory, packed=True)


def check_capacity(native, path):
    # 84 six-byte entries fill the leaf. Changing a one-byte rowid to
    # a nine-byte rowid exceeds the packed profile without adding a row.
    session(path, "CREATE TABLE t(v INTEGER) STRICT; INSERT INTO t VALUES " +
            ",".join(["(0)"] * 84) + ";", "ok changed")
    before = stamp(path)
    result = session(path, "SAVEPOINT s; UPDATE t SET rowid=-1 WHERE oid=1;"
                     "SELECT rowid FROM t WHERE rowid=1; RELEASE s;", "ok error rows ok")
    assert "capacity" in result[1] and result[2]["rows"] == [[1]]
    assert stamp(path) == before
    verify(native, path, "SELECT min(rowid),max(rowid),count(*) FROM t;", "1|84|84\n")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        native = oracle(directory)
        compare(native, directory)
        check_capacity(native, directory / "full.db")
    print("Rowid writes matched SQLite 3.54.1 in memory and on disk. Packed capacity refusal passed.")
