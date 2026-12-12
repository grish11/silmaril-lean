# Tracked source files in project SQLite

Run `sil project sqlite --source-tree` after [dumping the project](silmaril-projects.md).
The flag adds four tables to the canonical SQL and the same SQLite database, including
with `--httpvfs`. Without it, the schema and SQL digest are unchanged and Git is optional.
Readers can check `sqlite_schema` for `source_tree`. The CAS projection still expects the
default SQL and rejects an extended database supplied via `--sqlite`.

## What the roots identify

`tracked-worktree-subset.v1` describes selected files **at SQLite build time**.
It makes no claim about which sources produced a Lean dump or about repository cleanliness.
Keep the worktree and index still during the scan. Reads are sequential and do not form
an atomic snapshot.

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
- The flag requires Unix, Git and indexed paths. An unavailable index, non-UTF-8 names,
  unmerged or skip-worktree source entries, unsupported file types or read errors
  abort the scan before either output is replaced. There is no fallback to a disk walk.

## Tables and identifiers

| Table | Key | Other columns |
| --- | --- | --- |
| `source_tree` | `scope` (one row) | `profile`, `git_format`, `root_cid` |
| `source_directories` | `cid` | `git_oid` of the tree |
| `source_blobs` | `cid` | `git_oid` of the blob, `size` in bytes |
| `source_entries` | `parent_cid, name` | `mode`, `child_cid` |

Mode is octal text. `040000` points to a directory. `100644` (regular), `100755`
(executable) and `120000` (symlink) point to blobs. Identical subtrees and blobs
share rows. Git IDs use the repository's `sha1` or `sha256` format and the
[pinned Git object encoder](https://github.com/hiloopai/covalence/blob/050232b6f64c9e209cfa759955ecc5231692435e/crates/git/object/src/lib.rs).

Directory CIDs use Covalence's [candidate source profile](https://github.com/hiloopai/covalence/blob/050232b6f64c9e209cfa759955ecc5231692435e/crates/cas/vfs/SPEC.md)
`vc.cov.fs.x1.source.c20.f10` (DRISL/BLAKE3). It preserves executable and symlink
kinds and chunks files above 1 MiB. SQL blob CIDs always name the **whole** byte
sequence (raw/BLAKE3), even when the native directory refers to a chunk manifest.
Encoding uses temporary memory, with one file body at a time. Only names, modes,
sizes and identifiers are retained. The extension stores no bodies, link targets,
timestamps, checkout paths or commits. It neither fetches nor publishes objects.

## Queries

Get both root identifiers with their scope.

```sql
SELECT scope, profile, root_cid, git_format, git_oid
FROM source_tree JOIN source_directories ON cid = root_cid;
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
