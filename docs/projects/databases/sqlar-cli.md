# SQLAR command acceptance and transaction replay

The [executable](../../../tools/sqlar-lean/SqlarLean.lean) uses one
[pure front end](../../../Silmaril/Apps/Sqlar/Defs.lean) for all six
[archive operations](sqlar.md#operation-and-option-matrix). Replay covers
listing, removal, insert, update and the logical edit in create. It also
composes with [native listing](sqlar-native.md). Database publication,
filesystem extraction and the host interpreter remain outside the proof.
There is no native writer.

## Checked boundary

See the [public statements](../../../Silmaril/Apps/Sqlar/Thms.lean),
[message and replay definitions](../../../Silmaril/Apps/Sqlar/Replay.lean)
and [archive laws](../../../Silmaril/Formats/Sqlite/Sqlar/Thms.lean).

| Step | Public result |
|---|---|
| Argument tokens | `parse_iff` characterizes every run by the shared inductive `Cli.Scans` grammar on the dialect's normalized tokens, no help request, successful resolution and `Translates`. A stop excludes any accepted call. |
| Resolved options | `translate_iff` gives exactly one operation or default standalone insert, a nonempty archive and root, required operands and applicable options. `resolved_options` and `dialect_policy` cover the meanings of `-n`, glob defaults and selector normalization. `native_only_list` excludes writes in native mode. |
| List and remove | `accepted_plan` requires `Tree` and `selectorsOK`. `native_output` connects listing to the cursor projection. `slice_replay` gives the exact JSON effects, sequential deletion and UTF-8 stdout. `accepted_commit` identifies the unselected survivors for this slice. |
| Insert, update and create | `adds_input` gives source operands, compression and the live gate. Given admitted members, `adds_ready` requires exactly three valid trees, the old archive, sources and proposed result. `duplicate_refusal` covers repeated keys in either input. `adds_plan` gives the edit, JSON effects, empty extraction list and output lines. |
| Preview | `preview_replay` gives an empty packet, no edit or confirmation and unchanged rows for any cache. The same tree checks apply to the proposed result. |
| SQL bindings | `source_binding` connects admission to the five fields for each key and packed/raw choice. Under `Cached`, `put_replay` resolves every instruction and proves sequential deletes and replacements agree exactly with `Edit.apply` before ordering. |
| Authorization | `commit_iff` characterizes the exact expected readback. For an ordered input and successful plan, `ordered_commit_iff` accepts precisely a name-ordered permutation of the planned members. `accepted_put_commit` gives unique keys and exact membership. `put_key` and `update_skip` identify the only member at a replaced key and preserve the old member at a skipped key. |
| Host outcomes | `authorized_outcome` gives the old or expected SQLAR rows, the assumed unrelated-table frame and stdout under the contract below. `atomic_outcome` and `output_failure` also specialize the model to list and remove. |

Argument acceptance is relative to the repository grammar and normalization.
Full equivalence to SQLite argument spellings and glob behavior is open.

## One protocol for all live edits

1. The [interpreter](../../../tools/sqlar-lean/adapter.py) holds
   `BEGIN IMMEDIATE` while delivering the initial archive and source
   snapshots. Each source has a name, mode, mtime, contents and candidate
   encoding. Lean admits all members and validates the plan before sending
   any instructions. The interpreter also refuses duplicate names while
   constructing its cache.
2. The interpreter issues parameterized deletes, then
   `INSERT OR REPLACE INTO main.sqlar VALUES(?,?,?,?,?)` for each
   `(name, packed)` in source order. The replay model removes the previous
   row at that binary key and appends the binding. Distinct put keys ensure
   later instructions retain every earlier put.
3. In the same transaction the interpreter returns all five columns
   `ORDER BY name`, even for an empty edit. Lean admits the entire
   readback. If there are puts it sorts the expected members using
   `Native.byName`. With no puts the survivors retain their original
   order. The readback itself is never reordered. Lean compares every
   stored field, including exact BLOB bytes and the NULL/TEXT distinction.
   Valid rows determine unique decoded contents. An omitted, additional,
   changed, duplicated or misplaced row prevents authorization.
4. Only the exact line `commit` followed by LF authorizes COMMIT.
   An abort, truncated reply or EOF closes the transaction without commit.
   Lean emits the planned lines as UTF-8 with LF and flushes stdout only
   after successful interpreter exit.

Insert replaces every supplied key. Update skips a source if the original
archive has its name, mode and mtime, even when its size or contents
changed. Keys outside the edit retain their exact rows and decoded
contents. Create first erases all existing SQLAR keys. Standalone `-n`
disables packing. Shell `-n` previews the proposed deletes and puts
without opening a write transaction or publishing a file.

Standalone `-d` prints each deletion, with metadata under `-v`.
An unmatched glob succeeds without changing any rows. Shell `ar -rf`
requires every selector to match and includes descendants. Live shell
removal is silent. Removing a target can leave an archived link dangling.
Extraction still requires the target to be a selected regular file.

## Host premises and failures

The [archive and filesystem preconditions](sqlar.md#interpreter-preconditions-and-effects)
and the [native snapshot premises](sqlar-native.md#admission-and-trust)
still apply. The following assumptions connect replay to I/O.

- The input argv bytes reach Lean faithfully. The normal driver checks
  UTF-8 with Linux procfs. The private pipes faithfully carry JSON, byte
  frames and the reply. Both archive snapshots reflect actual storage
  classes and values in the same isolated transaction. The interpreter
  honors the gate and performs no further writes before committing.
- The scan enumerates exactly the requested stable sources, with accurate
  metadata and contents. `Cached` requires the binding lookup to retain
  the inputs to each successful `fromDisk`. File size equals the raw byte
  count. Lean checks chosen compressed bytes against raw bytes with its
  zlib decoder. Python's scanner, compressor and framing are trusted for
  faithful delivery and resource behavior. The readback guarantee relative
  to the admitted plan is independent of cache fidelity and correct SQL
  execution. A misreported source could still yield a wrong plan.
- The sole SQLAR key uses binary equality and ordering on UTF-8 names.
  SQLite supplies isolation, atomic commit and rollback. For unrelated
  ordinary tables assume that opening, schema checks, DDL, DML and commit
  have no side effects on their schema or logical rows. The model holds
  this observation fixed. The interpreter checks the reference DDL, rejects
  SQLAR triggers and extra indexes, and rejects inbound foreign keys on
  edit. Its integrity check can read unrelated pages. It never compares
  unrelated payloads on readback. Virtual table or extension side effects,
  derived views, SQLAR rowids and whole-file byte equality are outside
  the guarantee.
- Host exceptions, process exit and stdout writes are reported faithfully.
  A failed stdout write or flush can emit any prefix, including all bytes.
  Diagnostic wording and the number of stderr lines depend on the host.

| Caught event on an existing archive | Exit | SQLAR rows | Stdout |
|---|---|---|---|
| Help or usage refusal | 0 or 2 | Unchanged | Help only |
| Snapshot, planning or readback failure before authorization | 1 | Unchanged after rollback | Empty |
| Uncertain delivery of authorization, COMMIT error or lost completion | 1 | Old or fully committed | Empty |
| Output failure after successful interpreter exit | 1 | Fully committed for live edits | Possibly a prefix |
| Successful completion | 0 | Planned result | All planned bytes |

Listing and previews leave the logical archive unchanged. A nonzero
status after authorization does not establish rollback. Inspect the
archive before retrying. Forced termination may require journal recovery.
A missing table projects to an empty archive for adding operations.
Table existence and DDL are outside the row model. For a new file COMMIT
is in memory, followed by serialization and exclusive hard-link publication.
An error before linking leaves the destination absent under the stable
directory premise. An error after linking can leave it present. The model
does not establish publication or crash durability.

## Evidence and remaining work

```sh
make check CHECK_TARGETS='sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms +Silmaril.Apps.Sqlar.Thms'
bash tests/formats/sqlar/reference.sh --standalone
lake env leanchecker --fresh Silmaril.Apps.Sqlar.Thms
lake env leanchecker --fresh Silmaril.Cli.Spec.Sqlar.Thms
```

The [matrix](../../../tests/formats/sqlar/check.py) compares mixed-table
archives with the [pinned references](../../../tests/formats/sqlar/reference.sh).
It checks missing-source failures (SQLite shell writes to stdout, Lean
to stderr), update skips, replacements and previews. The shell accepts
some repeated sources and a trigger that deletes unrelated rows without
changing SQLAR. Lean refuses those inputs. Test peers alter valid encoded
bytes, metadata, order or membership. The real interpreter is tested
with missing authorization and a failing stdout after commit.

A next step is to move source header and byte-frame decoding into a pure
function and prove that successful decoding builds the cache relation.
This would narrow the pipe and source premises. Filesystem extraction
needs its own trace of exclusive creation and partial effects. SQL,
Python, OS calls, compilation and runtime behavior remain trusted.
