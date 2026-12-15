"""Generate the two upstream SQLite replay profiles in disposable files."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE = """
PRAGMA page_size=1024;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID;
CREATE INDEX "ix" ON "t"("v", "a");
WITH RECURSIVE n(i) AS (VALUES(0) UNION ALL SELECT i+1 FROM n WHERE i<479)
INSERT INTO t(a,v,b)
SELECT CASE WHEN i%2=0 THEN -9223372036854775808 ELSE 9223372036854775807 END,
       CASE WHEN i%3<>0 THEN i%5-2 END,
       CASE WHEN i<240 THEN -9223372036854775808+i/2 ELSE 9223372036854775807-(239-i/2) END
  FROM n ORDER BY (i*73)%480;
CREATE TABLE scratch(x);
INSERT INTO scratch VALUES(zeroblob(1500));
DROP TABLE scratch;
"""
PINS = {
    "source": "5a9e714140810b88c2b6b2b2ae7529f581c084ae0a5bcf9ff231252420042d70",
    "stock": "f8016418f8b4cfd2cb36f5649ca4106a810cf42d7dbad7cfaaed834996b67d41",
}


def main(shell):
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)

        def sql(db, query, readonly=False):
            flags = ['-readonly'] if readonly else []
            path = db if db == ':memory:' else folder / db
            return subprocess.check_output([
                shell, '-batch', '-bail', '-init', '/dev/null', *flags, path, query
            ], text=True)

        def lean(profile):
            subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
                            '--run', Path(__file__).with_name('LogicalSmoke.lean'), folder, profile],
                           check=True)

        assert sql(':memory:', 'select sqlite_source_id()').strip().endswith(
            '555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76')
        sql('source', SOURCE)
        source = (folder / 'source').read_bytes()
        (folder / 'stock').write_bytes(source)
        sql('stock', """pragma auto_vacuum=incremental;
            select writefile(file||'.start',readfile(file)) from pragma_database_list where name='main';
            vacuum main;""")
        assert (folder / 'stock.start').read_bytes() == source
        query = "select a,coalesce(v,'NULL'),b from t order by b,a"
        primary = sql('source', query, True)
        assert sql('stock', query, True) == primary
        (folder / 'primary').write_text(primary)
        for db, expected in PINS.items():
            assert hashlib.sha256((folder / db).read_bytes()).hexdigest() == expected
            assert sql(db, 'pragma integrity_check', True) == 'ok\n'
        stock = (folder / 'stock').read_bytes()
        changed = bytearray(stock)
        for i in (24, 92):
            changed[i:i+4] = source[i:i+4]
        (folder / 'cluster-counter').write_bytes(changed)
        assert sql('cluster-counter', 'pragma integrity_check', True) == 'ok\n'
        # Swap adjacent cells on the source's primary leaf without changing its records.
        out_of_order = bytearray(source)
        out_of_order[23560:23564] = source[23562:23564] + source[23560:23562]
        (folder / 'cluster-order').write_bytes(out_of_order)
        assert sql('cluster-order', 'pragma quick_check; pragma integrity_check', True) == 'ok\nrow not in PRIMARY KEY order for t\n'
        # The pinned stock target's last ix entry remains ordered after changing v=2 to 3.
        # The owner's row, pointer map, header, payload lengths and index shape stay unchanged.
        stale = bytearray(stock)
        assert stale[14524:14530] == bytes.fromhex('15 04 01 06 06 02')
        stale[14529] = 3
        (folder / 'cluster-stale-secondary').write_bytes(stale)
        assert sql('cluster-stale-secondary', query, True) == primary
        assert sql('cluster-stale-secondary', 'pragma quick_check; pragma integrity_check', True) == (
            'ok\nrow 480 missing from index ix\n')

        # Page 5 remains a b-tree child. Only its pointer-map parent (ix root 4) is wrong.
        bad_parent = bytearray(stock)
        assert bad_parent[1034:1039] == bytes.fromhex('05 00 00 00 04')
        bad_parent[1038] = 3
        (folder / 'cluster-bad-parent').write_bytes(bad_parent)
        assert 'Bad ptr map entry key=5 expected=(5,4) got=(5,3)' in sql(
            'cluster-bad-parent', 'pragma integrity_check', True)
        lean('cluster')

        config = 'pragma journal_mode=delete; pragma auto_vacuum=none; pragma page_size=512;'
        table = 'CREATE TABLE "t"("v" INT) STRICT;'
        sql('duplicates', config + table + 'insert into t(rowid,v) values(17,NULL),(-9,7),(0,7);')
        dense = (folder / 'duplicates').read_bytes()
        (folder / 'duplicates-stock').write_bytes(dense)
        sql('duplicates-stock', 'vacuum;')
        sql('dense-reordered', config + table + 'insert into t(rowid,v) values(17,7),(-9,NULL),(0,7); vacuum;')
        for db in ('duplicates', 'duplicates-stock', 'dense-reordered'):
            assert sql(db, 'pragma integrity_check', True) == 'ok\n'
            if db != 'dense-reordered':
                assert sql(db, "select coalesce(v,'NULL') from t order by rowid", True) == '7\n7\nNULL\n'
        lean('dense')
        assert (folder / 'source').read_bytes() == source
        assert (folder / 'duplicates').read_bytes() == dense


if __name__ == '__main__':
    main(sys.argv[1])
