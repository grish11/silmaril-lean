"""Generate original-scope VDBE snapshot controls using the pinned SQLite shell."""
from pathlib import Path
import subprocess
import sys


def main(shell, folder):
    folder = Path(folder)

    def sql(db, statements):
        return subprocess.check_output(
            [shell, '-batch', '-bail', '-init', '/dev/null', folder / db],
            input=statements, text=True,
        )

    common = '''
CREATE TABLE "VIRTUAL"("WITHOUT ROWID" INTEGER PRIMARY KEY, note BLOB, label TEXT);
PRAGMA user_version=123;
PRAGMA application_id=98765;
PRAGMA default_cache_size=256;
INSERT INTO "VIRTUAL" VALUES (-3, X'00EAFF','first'), (12,X'010000','é');
PRAGMA integrity_check;
'''
    for name, setup in [('quoted.db', ''), ('reserved.db', '.filectrl reserve_bytes 32\n'),
                        ('utf16.db', "PRAGMA encoding='UTF-16le';\n")]:
        assert sql(name, 'PRAGMA page_size=512;\n' + setup + common).splitlines()[-1] == 'ok'

    assert sql('without-rowid.db', '''
CREATE TABLE wr(id INTEGER PRIMARY KEY) WITHOUT ROWID;
INSERT INTO wr VALUES (1);
PRAGMA integrity_check;
''') == 'ok\n'

    simple = 'CREATE TABLE t(id INTEGER PRIMARY KEY, x BLOB);\n'
    assert sql('indexed.db', simple + 'CREATE INDEX ix ON t(x); PRAGMA integrity_check;') == 'ok\n'
    freed = sql('freelist.db', 'PRAGMA page_size=512;\n' + simple + '''
CREATE TABLE scratch(x);
INSERT INTO scratch VALUES (zeroblob(2000));
DROP TABLE scratch;
PRAGMA freelist_count;
PRAGMA integrity_check;
''').splitlines()
    assert len(freed) == 2 and int(freed[0]) > 0 and freed[1] == 'ok'
    assert sql('mapped.db', 'PRAGMA auto_vacuum=INCREMENTAL;\n' + simple +
               'PRAGMA integrity_check;') == 'ok\n'
    assert sql('overflow.db', 'PRAGMA page_size=512;\n.filectrl reserve_bytes 32\n' + simple +
               'INSERT INTO t VALUES (1, zeroblob(1800)); PRAGMA integrity_check;').splitlines() == ['32', 'ok']

    reserved = bytearray((folder / 'reserved.db').read_bytes())
    assert reserved[16:18] == b'\x02\x00' and reserved[20] == 32
    assert len(reserved) > 512 and len(reserved) % 512 == 0
    assert all(not any(reserved[n + 480:n + 512]) for n in range(0, len(reserved), 512))
    reserved[-1] = 0x7f  # A nonzero tail on a later page, outside all cell extents.
    (folder / 'bad-tail.db').write_bytes(reserved)


if __name__ == '__main__':
    main(*sys.argv[1:])
