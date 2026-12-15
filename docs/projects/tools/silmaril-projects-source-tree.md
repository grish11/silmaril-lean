# Tracked source files in project SQLite

After [dumping the project](silmaril-projects.md), `sil project sqlite` includes four
source tables in both the canonical SQL and SQLite by default on Unix in a Git checkout.
They disclose tracked names, modes, sizes and hashes. Review your staged paths before
sharing an export. `--httpvfs` uses the same selection.

| Option | Behavior |
| --- | --- |
| Default | Scan when there are indexed paths under `--dir`. Outside a worktree, with no indexed paths, or on non-Unix systems, report the omission on stderr and write the tree-free layout. |
| `--source-tree` | Require the scan. Fail if unavailable. |
| `--no-source-tree` | Skip Git and omit all four tables. This reproduces the SQL digest from `sil project check`, which checks the dump and registry without scanning sources. |

Readers can check `sqlite_schema` for `source_tree`. Absence means no scan. An empty
directory root means the scan found no surviving files after selection.

## How to read a root

The same selected files have two tree identifiers. `source_tree.root_cid` is the
Covalence BLAKE3 directory CID. The matching `source_directories.git_oid` is a
Git **tree** object ID. Neither identifies a commit.

Three labels explain how to reproduce those identifiers.

- `selection_policy` names the rules for choosing paths beneath `--dir`.
  The current policy is `tracked-worktree-subset.v1`.
- `encoding_profile` names Covalence's directory encoding and file chunking rules.
  The current profile is `vc.cov.fs.x1.source.c20.f10`.
- `git_format` names the repository's object hash algorithm, `sha1` or `sha256`.

Editing a selected file changes both tree identifiers while these labels stay the same.

## Which files count

The scan reads the working tree **at SQLite build time**. It cannot establish which
sources produced the Lean dump or whether the checkout is clean. Keep the worktree
and index still during the scan. Reads are sequential and do not form an atomic snapshot.

- Paths come from the Git index beneath `--dir`, relative to that directory even in a
  larger repository. Staged additions qualify. Untracked files (including ignored local
  files), staged removals, missing files, empty subdirectories and gitlinks are omitted.
  Git ignore rules do not remove already tracked files. Dependencies are never searched
  separately. Vendored files tracked under `--dir` are subject to the same rules.
- The dump, SQL and database paths are excluded even with custom names. Existing files
  are checked by device and inode, so hard links to them are also excluded. The scan
  skips components named `.git`, `.lake`, `.sil`, `_site`, `build`, `dist`, `target`,
  `node_modules` or `__pycache__`, files named `project.sql` or `dump.json`, and suffixes
  `.sqlite`, `.sqlite3`, `.db`, `-wal`, `-shm`, `-journal`, `.olean`, `.ilean` and `.o`.
  These case-sensitive rules can omit tracked fixtures. Keep other generated outputs untracked.
- Both roots use current file bytes and the owner execute bit, including unstaged changes,
  without Git filters or line-ending conversion. Symlinks contribute the literal link
  bytes. The scan never follows a symlink below the root. Neither root is read from
  `HEAD` or the index. Even on a clean checkout the Git tree ID can differ from the
  committed subtree.
- In a detected worktree, a Git command failure, non-UTF-8 names,
  unmerged or skip-worktree source entries, unsupported file types or read errors
  abort the scan before either output is replaced. There is no fallback to a disk walk.

## Tables and identifiers

| Table | Key | Other columns |
| --- | --- | --- |
| `source_tree` | `selection_policy` (one row) | `encoding_profile`, `git_format`, `root_cid` |
| `source_directories` | `cid` | `git_oid` of the tree |
| `source_blobs` | `cid` | `git_oid` of the blob, `size` in bytes |
| `source_entries` | `parent_cid, name` | `mode`, `child_cid` |

Mode is octal text. `040000` points to a directory. `100644` (regular), `100755`
(executable) and `120000` (symlink) point to blobs. Identical subtrees and blobs
share rows. Git IDs use the
[pinned Git object encoder](https://github.com/hiloopai/covalence/blob/050232b6f64c9e209cfa759955ecc5231692435e/crates/git/object/src/lib.rs).

Directory CIDs use Covalence's [candidate source profile](https://github.com/hiloopai/covalence/blob/050232b6f64c9e209cfa759955ecc5231692435e/crates/cas/vfs/SPEC.md)
(DRISL/BLAKE3). It preserves executable and symlink
kinds and chunks files above 1 MiB. SQL blob CIDs always name the **whole** byte
sequence (raw/BLAKE3), even when the native directory refers to a chunk manifest.
Encoding uses temporary memory, with one file body at a time. Only names, modes,
sizes and identifiers are retained. The extension stores no bodies, link targets,
timestamps, checkout paths or commits. It neither fetches nor publishes objects.

The builder hashes every selected file. The extra SQL and SQLite space
depends on the number of distinct directories, entries and blobs, and the lengths
of their names and identifiers.

## CAS and Explorer builds

[`cas pack --dump`](silmaril-universal-cas.md) uses the same defaults and switches.
With `--sqlite`, the supplied file determines whether a tree is expected. An explicit
switch enforces that choice. For an extended file, the packer requires a fresh scan
and checks the entire canonical projection, including the tree rows. It also accepts
legacy tree-free databases. Keep custom SQL outputs untracked so both scans agree.
The tree tables do not add source bodies to the CAS snapshot.

`make pages` uses the default. Use `make pages PAGES_TREE_FLAGS=--no-source-tree`
to opt out locally. The [Hosted CAS workflow](../../../.github/workflows/pages.yml)
defers the scan because its Lean worker has a partial checkout. On the runner it
requires a clean checkout of the requested revision and runs
`sil project attach-source-tree --db _site/project.sqlite` before rebuilding the
Explorer and testing the site. That command requires Git and a tree-free standalone
project database. It adds and checks only the four source tables in one transaction.

## Queries

Get the selection and encoding labels alongside both tree identifiers.

```sql
SELECT t.selection_policy, t.encoding_profile, t.git_format,
       t.root_cid, d.git_oid AS git_tree_oid
FROM source_tree t JOIN source_directories d ON d.cid = t.root_cid;
```

Find Markdown documents and registered artifact bytes by project-relative path.
A CID match establishes identical content. For a registered location, also match
`artifact_paths.artifact = artifacts.sid`, the local package and the relative path.

```sql
WITH RECURSIVE paths(path, mode, cid) AS (
  SELECT '', '040000', root_cid FROM source_tree
  UNION ALL
  SELECT CASE WHEN p.path = '' THEN e.name ELSE p.path || '/' || e.name END,
         e.mode, e.child_cid
  FROM paths p JOIN source_entries e ON p.cid = e.parent_cid
  WHERE p.mode = '040000'
)
SELECT p.path, p.cid, b.size, a.name AS artifact
FROM paths p
JOIN source_blobs b ON b.cid = p.cid
LEFT JOIN artifacts a ON a.cid = b.cid
WHERE p.mode IN ('100644', '100755') AND (p.path LIKE '%.md' OR a.cid IS NOT NULL)
ORDER BY p.path;
```
