# SQLAR command acceptance and removal replay

The [executable](../../../tools/sqlar-lean/SqlarLean.lean) uses one
[pure front end](../../../Silmaril/Apps/Sqlar/Defs.lean) for all six
[archive operations](sqlar.md#operation-and-option-matrix). The replay
proof covers listing and removal, including shell dry runs. It also
composes with [native listing](sqlar-native.md). There is no native writer.

## Checked boundary

| Step | Public result |
|---|---|
| Argument tokens | `parse_iff` characterizes every run by the shared inductive `Cli.Scans` grammar on the dialect's normalized tokens, no help request, successful resolution and `Translates`. A stop excludes any accepted call. |
| Resolved options | `translate_iff` gives exactly one operation or default standalone insert, a nonempty archive and root, required operands and applicable options. `resolved_options` and `dialect_policy` cover the meanings of `-n`, glob defaults and selector normalization. `native_only_list` excludes writes in native mode. |
| Listing and removal | `accepted_plan` gives necessary and sufficient conditions for a call and successful plan from the admitted members. The archive must satisfy `Tree` and `selectorsOK`. No source files are requested. `native_output` connects listing to the five-column cursor projection. |
| Instructions | `slice_replay` gives the exact JSON value for the effect message, sequential deletion on the stored rows, and UTF-8 output with a newline per line. There are no put or extraction instructions. Only live removal opens an edit transaction. |
| Authorization | `commit_iff` proves that the exact commit reply is issued if and only if the readback equals the planned archive. `accepted_commit` connects the accepted argv, live confirmation gate and reply to the unselected members, sequential deletion, empty filesystem effects and planned output. |
| Host outcomes | `atomic_outcome` and `output_failure` characterize the abstract database and stdout under the host contract below. |

See the [theorem statements](../../../Silmaril/Apps/Sqlar/Thms.lean) and
[message and replay definitions](../../../Silmaril/Apps/Sqlar/Replay.lean).
Argument resolution uses the repository grammar. The equivalence claim
starts with that grammar and the specified normalization. Equivalence
to all SQLite argument spellings and glob behavior is outside the proof.

## What a removal does

1. The [interpreter](../../../tools/sqlar-lean/adapter.py) holds
   `BEGIN IMMEDIATE` while delivering the initial snapshot and waiting
   for the plan. Lean checks the entire archive before sending keys.
2. The interpreter runs one parameterized `DELETE FROM main.sqlar WHERE name=?`
   per key. It returns a second ordered snapshot inside the same
   transaction. This costs another read and validation of every survivor.
3. Lean admits the readback and compares all five stored fields in order,
   including the exact encoded BLOBs. A valid row has unique decoded
   content, so this comparison also suffices for equality of the decoded
   archive. A different row, an omission, addition or reordering prevents
   authorization.
4. Only the exact line `commit` followed by LF authorizes COMMIT. The
   interpreter closes the transaction on refusal. Lean emits and flushes
   the planned stdout only after successful interpreter exit.

Standalone `-d` prints each deletion, with metadata under `-v`.
An unmatched glob succeeds without changing any rows. Shell `ar -rf`
requires every selector to match and includes descendants. Live shell
removal is silent. Shell `-n` previews the selected keys and opens no
write transaction. Removing a target can leave an archived link dangling.
Extraction still requires the target to be a selected regular file.

## Host premises and failures

The input argv bytes must reach Lean faithfully. The normal driver checks
UTF-8 using Linux procfs. The [archive and filesystem preconditions](sqlar.md#interpreter-preconditions-and-effects)
and the [native snapshot premises](sqlar-native.md#admission-and-trust)
still apply. The following assumptions connect the replay model to I/O.

- The private pipes carry the specified JSON values, byte frames and
  reply line faithfully. Both ordered snapshots represent the actual
  storage classes and bytes from the same SQLite transaction. The
  interpreter observes the commit gate and performs no intervening writes.
- SQL string equality on the admitted name column is binary. SQLite
  provides isolation, atomic commit and rollback. Unrelated tables have
  no dependent effects. The interpreter checks the reference schema,
  rejects triggers and additional indexes on SQLAR, and rejects inbound
  foreign keys on edit. It does not compare unrelated payloads on readback.
- Host exceptions, process exit and stdout writes are reported faithfully.
  A failed stdout write can emit any byte prefix. Diagnostic wording and
  the number of stderr lines depend on the host.

The readback theorem does not require the host to have performed the
correct deletes to reject a wrong SQLAR result. Its assurance depends on
a faithful readback. Preservation of unrelated tables' logical contents
and schema relies on the host frame assumption. Database page layout and
whole-file byte equality are outside the observation.

| Event | Exit | Database | Stdout |
|---|---|---|---|
| Help or usage refusal | 0 or 2 | Unchanged | Help only |
| Snapshot, selection or readback failure before authorization | 1 | Unchanged after rollback | Empty |
| Lost reply or failure around COMMIT | 1 | Old or fully committed | Empty |
| Output failure after successful interpreter exit | 1 | Fully committed for live removal | Possibly a prefix |
| Successful completion | 0 | Planned result | All planned bytes |

The table covers caught errors. Forced termination may require SQLite
journal recovery. Listing and previews leave the database unchanged in
all modeled cases. A nonzero status after authorization does not establish
rollback. Inspect the archive before retrying.

## Evidence and remaining work

```sh
make check CHECK_TARGETS='sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms +Silmaril.Apps.Sqlar.Thms'
bash tests/formats/sqlar/reference.sh --standalone
lake env leanchecker --fresh Silmaril.Apps.Sqlar.Thms
lake env leanchecker --fresh Silmaril.Cli.Spec.Sqlar.Thms
```

The [matrix](../../../tests/formats/sqlar/check.py) uses the
[pinned references](../../../tests/formats/sqlar/reference.sh) on
mixed-table archives. It also exercises a peer changing one survivor
byte, EOF and truncated authorization at the real interpreter, and a
post-commit stdout failure.

Create, insert, update and extract retain their existing plan guarantees.
Their effect interpreter is outside the replay proof. The next tractable
step is to prove cached put replay by name and packed/raw choice for
insert and update, then extend the readback gate to those operations.
Extraction needs a separate trace of exclusive creation and partial
filesystem effects. Python, SQLite, OS calls, serialization, compilation
and runtime behavior remain outside the kernel proof.
