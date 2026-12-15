"""Run under lake env after building Silmaril.Project.Defs, passing the project binary."""
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile

sil = Path(sys.argv[1]).resolve()
fixtures = Path(__file__).parent
query = """
SELECT i.decl, i.module, r.registration_module, r.kind, r.scope, r.priority
FROM lean_instances i JOIN lean_instance_registrations r USING (decl)
WHERE i.class_decl = 'IndexTest.Mark'
ORDER BY i.decl, r.registration_module, r.kind, r.scope, r.priority
"""

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])

    def run(*args):
        subprocess.run(args, env=env, cwd=root, check=True)

    shutil.copy("lean-toolchain", root)
    (root / "lakefile.toml").write_text('name = "index_test"\n')
    for name in ("IndexBase", "IndexUse"):
        shutil.copy(fixtures / (name + ".lean"), root)
        run("lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean")

    out = root / ".lake/silmaril"

    def dump(modules):
        (root / "silmaril.toml").write_text(
            'schema = "silmaril.project.v0.1"\n'
            f'sid = "{"1" * 64}"\nmodules = {json.dumps(modules)}\n'
        )
        run(sil, "dump", "--no-build")
        return (out / "dump.json").read_bytes()

    # A transitive import also selected directly must count exactly once.
    direct = json.loads(dump(["IndexUse", "IndexBase"]))["class_index"]
    first = dump(["IndexUse"])
    assert direct == json.loads(first)["class_index"]
    run(sil, "sqlite")
    sql = (out / "project.sql").read_bytes()
    assert dump(["IndexUse"]) == first
    run(sil, "sqlite", "--httpvfs")
    assert (out / "project.sql").read_bytes() == sql

    db = sqlite3.connect((out / "project.sqlite").as_uri() + "?mode=ro", uri=True)
    assert not db.execute("PRAGMA foreign_key_check").fetchall()
    # Init is imported by the fixtures. Lean and Mathlib are only in the dump driver.
    classes = dict(db.execute("SELECT decl, module FROM lean_classes"))
    assert classes["Add"] == "Init.Prelude"
    for table, col in [("lean_classes", "module"), ("lean_instances", "module"),
                       ("lean_instance_registrations", "registration_module")]:
        assert all(m.startswith("Init.") or m in ("IndexBase", "IndexUse")
                   for (m,) in db.execute(f"SELECT DISTINCT {col} FROM {table}"))
    assert classes["IndexTest.Mark"] == classes["IndexTest.Child"] == "IndexBase"
    assert db.execute(query).fetchall() == [
        ("IndexTest.Child.toMark", "IndexBase", "IndexBase", "global", "", 1000),
        ("IndexTest.extra", "IndexBase", "IndexUse", "default", "", 60),
        ("IndexTest.extra", "IndexBase", "IndexUse", "global", "", 700),
        ("IndexTest.fallback", "IndexBase", "IndexBase", "default", "", 70),
        ("IndexTest.instMarkBool", "IndexBase", "IndexBase", "global", "", 1000),
        ("IndexTest.listMark", "IndexBase", "IndexBase", "global", "", 812),
        ("IndexTest.scopedMark", "IndexBase", "IndexBase", "scoped", "IndexTest", 1000),
    ]
    assert not db.execute("SELECT 1 FROM lean_instances WHERE decl IN "
                          "('IndexTest.helper', 'IndexTest.localMark')").fetchall()
    plan = [r[3] for r in db.execute("EXPLAIN QUERY PLAN " + query)]
    assert any("SEARCH" in p and "class_decl=?" in p for p in plan), plan
    assert any("SEARCH" in p and "(decl=?)" in p for p in plan), plan
