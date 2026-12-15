//! The optional SQLite tree describes working bytes even when the index disagrees.
#![cfg(unix)]

use covalence_cas_memory::MemoryCas;
use covalence_cas_vfs::{Entry, Path as VPath, Profile, Tree};
use covalence_lib_cid::Blake3;
use rusqlite::Connection;
use std::{
    fs,
    os::unix::fs::{PermissionsExt, symlink},
    path::Path,
    process::{Command, Output},
    sync::Arc,
};

fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(dir)
        .args(["-c", "core.autocrlf=false", "-c", "core.filemode=true"])
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap().trim_end().to_owned()
}

fn sqlite(dir: &Path, enabled: bool) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_silmaril-project"));
    cmd.args(["sqlite", "--httpvfs", "--dir"])
        .arg(dir)
        .args(["--dump", "input", "--sql", "text", "--db"])
        .arg(dir.join("database"));
    if enabled {
        cmd.arg("--source-tree");
    }
    cmd.output().unwrap()
}

fn build(dir: &Path) -> Connection {
    let out = sqlite(dir, true);
    assert!(out.status.success(), "{out:?}");
    Connection::open(dir.join("database")).unwrap()
}

fn query(db: &Connection, sql: &str) -> String {
    db.query_row(sql, [], |row| row.get(0)).unwrap()
}

const ROOT: &str = "SELECT root_cid FROM source_tree";
const OID: &str = "SELECT git_oid FROM source_directories JOIN source_tree ON cid=root_cid";
const DUMP: &[u8] = include_bytes!("project/no-manifest/dump.json");

#[test]
fn subtree_matches_git_and_covalence_and_tracks_dirty_changes() {
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path();
    git(repo, &["init", "--object-format=sha1"]);
    let dir = repo.join("pkg");
    fs::create_dir(&dir).unwrap();
    fs::write(repo.join("sibling"), "outside").unwrap();
    fs::write(repo.join(".gitignore"), "ignored\n").unwrap();

    let large = vec![42; (1 << 20) + 1];
    let mut expected = Tree::empty(Arc::new(MemoryCas::default()), Profile::CANDIDATE).unwrap();
    for (name, bytes, executable) in [
        ("a/README.md", &b"unique body"[..], false),
        ("copy/README.md", &b"unique body"[..], false),
        ("a.lean", &b""[..], true), // Git compares a directory as if suffixed by '/'
        ("l'arge", large.as_slice(), false),
    ] {
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        fs::set_permissions(
            &path,
            fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 }),
        )
        .unwrap();
        expected = expected
            .write(&VPath::parse(name).unwrap(), bytes, executable)
            .unwrap();
    }
    symlink("../sibling", dir.join("link")).unwrap();
    expected = expected
        .insert(&VPath::parse("link").unwrap(), Entry::symlink("../sibling"))
        .unwrap();
    git(repo, &["add", "-f", "."]);
    let oid = git(repo, &["write-tree", "--prefix=pkg/"]);
    fs::write(dir.join("input"), DUMP).unwrap();
    fs::write(dir.join("untracked"), "untracked").unwrap();
    fs::write(dir.join("ignored"), "ignored").unwrap();
    let db = build(&dir);
    assert_eq!(query(&db, ROOT), expected.root().to_string());
    assert_eq!(query(&db, OID), oid);
    let labels = |db: &Connection| {
        query(
            db,
            "SELECT selection_policy || ' ' || encoding_profile || ' ' || git_format FROM source_tree",
        )
    };
    let clean_labels = labels(&db);
    assert_eq!(
        clean_labels,
        "tracked-worktree-subset.v1 vc.cov.fs.x1.source.c20.f10 sha1"
    );
    assert_eq!(
        query(
            &db,
            "SELECT group_concat(mode, ',') FROM (SELECT mode FROM source_entries ORDER BY mode)"
        ),
        "040000,040000,100644,100644,100755,120000"
    );
    assert_eq!(
        query(&db, "SELECT cid FROM source_blobs WHERE size > 1048576"),
        Blake3::of(&large).to_string()
    );
    assert_eq!(
        query(
            &db,
            "SELECT child_cid FROM source_entries WHERE name='link'"
        ),
        Blake3::of(b"../sibling").to_string()
    );
    let text = fs::read_to_string(dir.join("text")).unwrap();
    for absent in [
        "unique body",
        "sibling",
        "untracked",
        "'ignored'",
        repo.to_str().unwrap(),
    ] {
        assert!(!text.contains(absent));
    }
    drop(db);
    fs::write(repo.join("sibling"), "changed").unwrap();
    build(&dir);
    assert_eq!(text, fs::read_to_string(dir.join("text")).unwrap());

    fs::write(dir.join("a.lean"), "staged").unwrap();
    git(&dir, &["add", "a.lean"]);
    fs::write(dir.join("a.lean"), "working").unwrap();
    fs::set_permissions(dir.join("a.lean"), fs::Permissions::from_mode(0o644)).unwrap();
    fs::remove_dir_all(dir.join("copy")).unwrap();
    let dirty = build(&dir);
    assert_eq!(labels(&dirty), clean_labels);
    assert_ne!(query(&dirty, ROOT), expected.root().to_string());
    assert_ne!(query(&dirty, OID), oid);
    assert_ne!(
        query(&dirty, OID),
        git(repo, &["write-tree", "--prefix=pkg/"])
    );
    git(&dir, &["add", "-u", "."]);
    assert_eq!(
        query(&dirty, OID),
        git(repo, &["write-tree", "--prefix=pkg/"])
    );
}

#[test]
fn excludes_tracked_outputs_and_gitlinks_even_in_sha256_repos() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    git(dir, &["init", "--object-format=sha256"]);
    fs::write(dir.join("x"), b"").unwrap();
    git(dir, &["add", "-f", "x"]);
    let expected = git(dir, &["write-tree"]);
    fs::write(dir.join("input"), DUMP).unwrap();
    for path in [
        "database",
        "text",
        "other.sqlite",
        ".lake/X.lean",
        "build/X.lean",
        "target/out",
        "_site/index.html",
    ] {
        let path = dir.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "generated").unwrap();
    }
    git(dir, &["add", "-f", "."]);
    git(
        dir,
        &[
            "update-index",
            "--add",
            "--cacheinfo",
            &format!("160000,{},sub", "1".repeat(64)),
        ],
    );
    for _ in 0..2 {
        let db = build(dir);
        assert_eq!(query(&db, OID), expected);
        assert_eq!(query(&db, "SELECT git_format FROM source_tree"), "sha256");
        assert_eq!(
            query(&db, "SELECT cid FROM source_blobs"),
            "bafkr4ifpcne3t5pzugtkaqcn5i3nzskjtpfslsnnyejlpte2spfoihzsmi"
        );
    }
}

#[test]
fn unavailable_git_or_replaced_parent_never_substitutes_a_root() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("input"), DUMP).unwrap();
    assert!(sqlite(dir, false).status.success());
    assert!(
        !fs::read_to_string(dir.join("text"))
            .unwrap()
            .contains("CREATE TABLE source_tree(")
    );
    let original = fs::read(dir.join("database")).unwrap();
    assert!(!sqlite(dir, true).status.success());
    git(dir, &["init"]);
    assert!(!sqlite(dir, true).status.success()); // missing index
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/input"), "x").unwrap();
    git(dir, &["add", "-f", "src"]);
    fs::remove_dir_all(dir.join("src")).unwrap();
    git(dir, &["update-index", "--skip-worktree", "src/input"]);
    assert!(!sqlite(dir, false).status.success());
    assert!(!sqlite(dir, true).status.success());
    git(dir, &["update-index", "--no-skip-worktree", "src/input"]);
    symlink(".", dir.join("src")).unwrap();
    assert!(!sqlite(dir, true).status.success());
    assert_eq!(original, fs::read(dir.join("database")).unwrap());
}

fn project(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

fn success(out: Output) -> String {
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

fn indexed_project(dir: &Path) {
    git(dir, &["init"]);
    fs::write(
        dir.join("silmaril.toml"),
        format!(
            "schema = 'silmaril.project.v0.1'\nname = 'test'\nsid = '{}'\nmodules = ['X']\n",
            "1".repeat(64)
        ),
    )
    .unwrap();
    fs::write(dir.join("X.lean"), "-- body only on disk").unwrap();
    git(dir, &["add", "-f", "silmaril.toml", "X.lean"]);
    fs::write(dir.join("private-untracked"), "x").unwrap();
    let mut dump: serde_json::Value = serde_json::from_slice(DUMP).unwrap();
    dump["class_index"] = serde_json::json!({
        "classes": [{"module":"X", "decl":"C"}], "instances":[], "registrations":[]
    });
    fs::write(dir.join("dump.json"), dump.to_string()).unwrap();
}

#[test]
fn default_cas_projection_round_trips_and_rechecks_supplied_tree() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    indexed_project(dir);
    let run = |args: &[&str]| project(dir, args);
    success(run(&["sqlite", "--httpvfs", "--dump", "dump.json"]));
    let path = ".lake/silmaril/project.sqlite";
    let expected = fs::read_to_string(dir.join(".lake/silmaril/project.sql")).unwrap();
    for absent in ["private-untracked", "body only on disk"] {
        assert!(!expected.contains(absent));
    }
    let pack = |extra: &[&str]| {
        let mut args = vec![
            "cas",
            "pack",
            "--dump",
            "dump.json",
            "--store",
            "dir:blocks",
        ];
        args.extend_from_slice(extra);
        run(&args)
    };
    let snapshot = success(pack(&[]));
    assert_eq!(snapshot, success(pack(&["--sqlite", path])));
    success(run(&["cas", "verify", &snapshot, "--store", "dir:blocks"]));
    success(run(&[
        "cas",
        "materialize",
        &snapshot,
        "--store",
        "dir:blocks",
        "--out",
        "restored",
    ]));
    let restored = dir.join("restored");
    assert_eq!(
        expected,
        fs::read_to_string(restored.join(".lake/silmaril/project.sql")).unwrap()
    );
    assert_eq!(
        fs::read(dir.join(path)).unwrap(),
        fs::read(restored.join(path)).unwrap()
    );
    let db = Connection::open(dir.join(path)).unwrap();
    assert_eq!(query(&db, "SELECT decl FROM lean_classes"), "C");
    assert_eq!(
        query(&db, "SELECT selection_policy FROM source_tree"),
        "tracked-worktree-subset.v1"
    );
    assert!(
        !pack(&["--sqlite", path, "--no-source-tree"])
            .status
            .success()
    );
    fs::write(dir.join("X.lean"), "changed").unwrap();
    assert!(!pack(&["--sqlite", path]).status.success());
    fs::write(dir.join("X.lean"), "-- body only on disk").unwrap();
    db.execute_batch("UPDATE source_entries SET name='forged' WHERE name='X.lean'")
        .unwrap();
    assert!(!pack(&["--sqlite", path]).status.success());
    db.execute_batch("DROP TABLE source_tree").unwrap();
    assert!(!pack(&["--sqlite", path]).status.success());
    drop(db);
    success(run(&[
        "sqlite",
        "--no-source-tree",
        "--httpvfs",
        "--dump",
        "dump.json",
    ]));
    assert_eq!(
        success(pack(&["--sqlite", path])),
        success(pack(&["--no-source-tree"]))
    );
    assert!(!pack(&["--sqlite", path, "--source-tree"]).status.success());
}

#[test]
fn release_runner_attaches_the_same_tree_to_a_tree_free_site_once() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    indexed_project(dir);
    let run = |args: &[&str]| project(dir, args);
    success(run(&["sqlite", "--httpvfs", "--dump", "dump.json"]));
    let direct = Connection::open(dir.join(".lake/silmaril/project.sqlite")).unwrap();
    let site = "_site/project.sqlite";
    success(run(&[
        "sqlite",
        "--httpvfs",
        "--no-source-tree",
        "--db",
        site,
        "--dump",
        "dump.json",
    ]));
    let db = Connection::open(dir.join(site)).unwrap();
    db.execute_batch("CREATE TABLE corpus_test(x TEXT); INSERT INTO corpus_test VALUES('kept')")
        .unwrap();
    let attach = || run(&["attach-source-tree", "--db", site]);
    success(attach());
    assert!(!attach().status.success());
    assert_eq!(query(&db, ROOT), query(&direct, ROOT));
    assert_eq!(query(&db, OID), query(&direct, OID));
    assert_eq!(query(&db, "SELECT x FROM corpus_test"), "kept");
    assert_eq!(query(&db, "SELECT decl FROM lean_classes"), "C");
    assert_eq!(query(&db, "PRAGMA integrity_check"), "ok");
    drop(db);
    success(run(&["explore", "--db", site, "--out", "_site/index.html"]));
    success(run(&[
        "cas",
        "pack-site",
        "--dir",
        "_site",
        "--store",
        "dir:blocks",
    ]));
}
