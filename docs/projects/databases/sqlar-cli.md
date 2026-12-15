# SQLAR command acceptance and effect replay

The [executable](../../../tools/sqlar-lean/SqlarLean.lean) uses one
[pure front end](../../../Silmaril/Apps/Sqlar/Defs.lean) for all six
[archive operations](sqlar.md#operation-and-option-matrix). Replay covers
listing, removal, insert, update and the logical edit in create. It also
composes with [native listing](sqlar-native.md) and models
[ordered extraction of flat regular files](#ordered-extraction-and-completion),
[one explicit directory with direct regular children](#one-explicit-directory),
[implicit parents in regular trees](#implicit-parents-in-regular-trees)
and mixed trees with [ordered directory creation](#ordered-directory-creation),
[non-link member visits](#non-link-member-visits) and
[symbolic links](#ordered-symbolic-links)
under a host contract. [Extraction replay](#extraction-from-an-accepted-packet)
composes those phases with a [checked completion record](#extraction-completion-record). Database publication
and the host interpreter remain outside the proof. There is no native writer.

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
| Source bytes | `Frames.sources_sound` constructs the `Cached` relation from an accepted operand-ordered snapshot. `Frames.put_span` locates each put in the input bytes. `Frames.sources_replay` gives the effect packet, exact bindings and resulting rows without a separate `Cached` premise. |
| SQL bindings | `source_binding` connects admission to the five fields for each key and packed/raw choice. Under `Cached`, `put_replay` resolves every instruction and proves sequential deletes and replacements agree exactly with `Edit.apply` before ordering. |
| Authorization | `commit_iff` characterizes the exact expected readback. For an ordered input and successful plan, `ordered_commit_iff` accepts precisely a name-ordered permutation of the planned members. `accepted_put_commit` gives unique keys and exact membership. `put_key` and `update_skip` identify the only member at a replaced key and preserve the old member at a skipped key. |
| Host outcomes | `authorized_outcome` gives the old or expected SQLAR rows, the assumed unrelated-table frame and stdout under the contract below. `atomic_outcome` and `output_failure` also specialize the model to list and remove. |
| One-file extraction | `OneFile.file_replay` connects the actual write key and initial archive frames to ordered file effects and the resulting node for each modeled stage. |
| Flat regular files | `FlatFiles.planned` establishes distinct keys and install order. `preflight`, `interrupted` and `finished` give the visible effects. `completion` and `success` connect them to exit status and stdout. |
| One explicit directory | `OneDir.planned` derives the directory and file phases from the packet. `success` proves equality with the functional filesystem. `refusal`, `first_write_error` and `finalized` describe specific stopping points. |
| Regular trees | `Parents.planned` derives the partition of the footprint into files and directories. `implicit_iff` identifies the directories that skip metadata. `order`, `preflight`, `success` and `first_write_error` cover the existing phases at the indicated stopping points. |
| Directory metadata | `DirLoop.interrupted` gives the filesystem when reverse finalization stops at any selected directory. `completion` relates that state to the interpreter reply and stdout. |
| One symbolic link | `OneLink.planned` derives the distinct regular target and link-last order. `replay` gives the exact link node and preserves the installed target through every modeled link stage. |
| One link with selected directories | `MixedLink.handoff` establishes the input to reverse finalization. `link_failure`, `interrupted` and `success` distinguish the resulting filesystems. |
| Any admitted number of links | `LinkLoop.planned` and `selected_links` derive the order from accepted arguments, decoded frames and the live plan. `interrupted` covers any first link stop. `handoff`, `directory_stop`, `success` and `completion` compose with directory metadata and CLI output. |
| Directory creation in the same mixed plan | `MkdirLoop.layout` and `parents_before` identify the ordered footprint. `interrupted` and `stopped` give the first stop and bypass all later phases. `handoff` gives the existing pre-file state. |
| Mixed visits after mkdir | `MemberLoop.planned` keeps selected directories in the ordered visit list. `interrupted` and `stopped` give the first failure and bypass links and finalization. `handoff` yields `LinkLoop.prior`. |
| Complete mixed replay | `Extraction.replay` gives the selection, write packet and exact modeled filesystem, status and stdout for the first reached stop or success. |
| Extraction completion record | `Receipt.check_iff` and `extent_bound` characterize the bytes and maximum read. `gate_iff` characterizes authorization. `replay` derives the clean-reply premise of `Extraction.replay` under truthful per-key reporting. |
| Both transmitted snapshots | `Handoff.prepare_iff` and `planned` connect the received bytes to one archive, plan, full receipt dictionary and schedule. `reference_iff` characterizes agreement with another admitted tree by exact ordered five-column equality. |

Argument acceptance is relative to the repository grammar and normalization.
Full equivalence to SQLite argument spellings and glob behavior is open.

## Snapshot format and admissibility

The [pure decoder](../../../Silmaril/Apps/Sqlar/Frames.lean) is the one
called by the driver. The initial archive, sources and edit readback
each use the same private framing. The adapter buffers one snapshot
before emission. The driver reads an eight-byte envelope, checks its
bounds and then reads exactly the declared body. This replaces the
former JSON null terminator. Effect JSON and the commit reply are unchanged.

| Part | Encoding and checks |
|---|---|
| Envelope | Two unsigned big-endian 32-bit integers, frame count then body length. At most 1,024 frames and 64 MiB per body. An empty snapshot has eight zero bytes. |
| Header | At most 32,768 bytes before LF. The UTF-8 line must parse as a `Header` and equal its exact compact JSON re-encoding. All eight keys are required, in lexical order. This excludes extra or repeated JSON keys and noncanonical escapes. |
| Payload | Exactly `raw` bytes followed by exactly `packed` bytes, with no delimiter or escaping. LF and NUL are ordinary payload bytes. The raw lengths sum to at most 16 MiB. The final frame ends exactly at the end of the body. |
| Shape | A blob has no target and `size = raw`. A directory has tag `null`, no target and size 0. A link has tag `text`, a string target and size −1. Directories and links have zero raw and packed lengths. Names are unique throughout the snapshot. |
| Source admission | One contiguous block per requested operand, in order. Its first frame names that operand. Only a directory can be followed by descendants with that name and a slash as prefix. Each frame must pass `fromDisk`. The planner additionally checks tree compatibility. |

`Frames.decode_sound` proves that the decoded list partitions the whole
body in wire order. Each span fixes the canonical header bytes, LF, raw
and packed slices. `span_sizes` gives their actual lengths and strict
progress. `changed_extent` excludes any shorter or longer body with
the same accepted envelope. A missing frame, extra frame beyond the
count, incomplete payload or leftover byte within the body precludes
this partition. `sources_sound` gives ordered equality of the individual
admissions with the source members and an unambiguous lookup by name.
`frame_binding` also checks the header size against the planned row.
The archive and readback paths use `admit` on the stored fields.

These are soundness results for accepted bytes. They do not prove a
round trip for the Python encoder or correctness of the Lean JSON
library against an independent JSON specification. Failure during source
decoding precedes the effect packet. EOF during a read is an error.
Bytes *outside* the declared body belong to the next protocol phase.
Unexpected output after the last phase fails the command before stdout,
possibly **after authorization or filesystem effects**. The protocol
assumes a responsive peer and correct phase boundaries.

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
- Source enumeration must be complete and truthful. The block check
  cannot detect a fabricated or omitted descendant of an operand
  directory or certify sibling order, file identity, metadata or raw
  contents. Stable paths and faithful filesystem reads remain premises.
- Python must retain the same values it transmits when binding SQL. The
  proof constructs a logical cache from the received bytes. It cannot
  inspect the Python dictionary. The readback guarantee relative to the
  admitted plan is independent of cache fidelity and correct SQL execution.
- Lean checks chosen compressed bytes against the received raw bytes
  with its zlib decoder. An unused candidate need not decode. Neither
  optimal compression nor a resource bound on inflate, JSON parsing or
  total process memory follows from the snapshot limits.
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
| Uncertain delivery of authorization, COMMIT error, trailing peer output or lost completion | 1 | Old or fully committed | Empty |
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

## One regular file

The [effect model](../../../Silmaril/Apps/Sqlar/OneFile.lean) covers one
selected regular file whose name is a single component. The archive can
contain other members. All current admission and planner checks still
apply. The model neither enables requests nor changes the wire protocol.

- `OneFile.one_iff` identifies a singleton write in a successful plan
  exactly when extraction is live and the selection is a singleton.
  `write_key` gives the packet with just that write key, no SQL edit
  or source operands, and either the verbose member name or no lines.
  A dry run sends no write keys and does not test destination freshness.
- `file_frame` uses the driver's `Frames.decode?` and
  `mapM Frames.Frame.archived`. It locates the stored BLOB in a byte
  span, relates the raw bytes to that BLOB by the checked codec choice
  and resolves the unique key in the initial archive cache. The row and
  cache agree on the exact mode, mtime and decoded content.
- `unsafe_frame` rejects the whole archive if even an unselected name
  fails `relative`. `refusal` leaves the model unchanged on pre-create
  failure, an unsafe component, reserved name or occupied target.
  `exclusive` protects an occupied key even if supplied with events.
- Given a fresh, unreserved key, `file_replay` interprets the ordered
  effects at that key. Installation yields `Member.node` and matches
  `install` there. Every other modeled key is unchanged at every stage.
  The low nine permission bits agree with the planner's remainder
  modulo 512. Special permission bits are never requested.

### Observations on failure

The [adapter](../../../tools/sqlar-lean/adapter.py) ends the read
transaction before extraction. It refuses existing targets, including
dangling links, and reserves the archive's sidecar names. It opens the
leaf with `O_CREAT | O_EXCL | O_NOFOLLOW`, writes through that descriptor,
checks the returned byte count, flushes, calls `fchmod`, sets the
timestamp and checks the observed mtime in nanoseconds.

| Last progress | File visible at the destination | Permissions | Mtime |
|---|---|---|---|
| Refused before creation | Unchanged | Unchanged | Unchanged |
| Created, write or flush failed | Any prefix of the exact decoded bytes, including empty or complete | 0600 | Unspecified |
| Full write, chmod failed | Complete bytes | 0600 | Unspecified |
| Chmod succeeded, timestamp setting or readback failed | Complete bytes | Archived low nine bits | Unspecified, possibly clamped |
| Installed | Complete bytes | Archived low nine bits | Archived seconds |

These are visible effects, with buffered writes aggregated into one
prefix. An absent mtime in a partial node means unobserved. Caught
interpreter failures exit 1 with diagnostics on stderr and no normal
stdout. There is no rollback. Close, interpreter completion or stdout
can fail after installation. A stdout failure can leave a prefix of
the planned output. Retrying cannot overwrite the partial file.

### Filesystem premises

The Python archive cache must retain the decoded bytes and metadata
sent to Lean. Assume an exclusively controlled, stable, case-sensitive
destination root and a faithful mapping of keys to distinct entries.
Directory descriptors and the leaf must resolve to those entries.
Assume atomic exclusive create or failure without creation, initial
mode 0600 under umask 077 without ACL interference, sequential prefix
writes on the new descriptor, and all-or-nothing chmod. Time setting
and readback must faithfully report the timestamp at completion.
The theorem is conditional on the reported progress and these host
semantics. Syscall behavior, liveness, resolution races, destination-root
metadata, publication and durability remain outside the proof.

## Ordered extraction and completion

The [batch model](../../../Silmaril/Apps/Sqlar/FlatFiles.lean) covers
a successful live extraction plan in which **every selected member**
is a regular file with a single-component name. The archive may contain
unselected links, directories and unrelated tables. The same filesystem
premises apply to every selected key. Admission is unchanged.

`FlatFiles.planned` derives `Ready` from the real archive frame decoder,
admission and planner. The write list filters the archive in snapshot
order (`ORDER BY name` in the SQL adapter). Repeating or reordering
selectors cannot dictate install order. The archive tree supplies distinct
keys. The packet carries those keys in order and has empty SQL edits.
Each cached regular file has the exact decoded content, mode and mtime.

Python sorts the write list stably by whether the cached data is text.
The model uses a stable partition on that Boolean. Every selected sort
key is false, so the original packet order survives. Flat regular files
need no directory creation or finalization. The adapter's unordered
top-level occupancy and reservation checks finish **before any create**.
An occupied or reserved last key therefore blocks even the first file.

After preflight the model iterates the ordered keys, reusing the
one-file trace and effects. A visit records an attempted key and its
visible progress. These visits are proof observations, never wire
messages. A stop must name the first failed iteration in the selection.
`interrupted` proves the exact visited prefix for any split into
predecessors, current member and suffix. Every predecessor retains its
installed node. Only the current key may have partial effects, as in
the table above. A failed close can leave that key fully installed.
No suffix key is visited. Other keys remain unchanged. Failure during
preflight or before the first create leaves all targets unchanged.

### CLI completion

`FlatFiles.completion` uses the same `completedOutput?` and `stdout`
as the [driver](../../../tools/sqlar-lean/SqlarLean.lean). A reply of
`some code` represents a matching [completion record](#extraction-completion-record)
for nonempty writes, clean pipe EOF and a successful wait. `none`
includes rejected records, trailing data and read or wait errors.
Truthful records and host operations remain premises.

| Event | Filesystem | CLI status | Normal stdout |
|---|---|---|---|
| Install failure | As far as the failed iteration | 1 | Empty |
| Missing completion or nonzero child exit after all installs | Every file remains installed | 1 | Empty |
| Accepted completion, caught stdout write or flush error | Every file remains installed | 1 | Any byte prefix, possibly ending inside a UTF-8 character |
| Accepted completion and successful stdout flush | Every file remains installed | 0 | All planned bytes |

`finished` preserves the installed nodes for **any** eventual reply
and output outcome, including for a singleton. `success` proves that
status zero implies agreement with the functional install at every
selected key and exact planned stdout under the completion premise.
Status 1 alone cannot identify the last installed file. The observation
assumes stdout and stderr do not alias the destination files, caught
errors are reported faithfully and completion has no further filesystem
effects. Signals, concurrent changes and crashes are outside the model.

## One explicit directory

The [directory model](../../../Silmaril/Apps/Sqlar/OneDir.lean) starts
with the initial archive frames and a successful live plan. The filtered
snapshot must start with one explicit, single-component directory
`d`, followed only by regular files whose components are `[d, leaf]`.
This includes an empty directory. The SQL adapter orders by name, so
the prefix `d` precedes `d/leaf`. The theorem takes this selection
order as a premise. `Profile` specifies both the split components and
the literal spelling `d/leaf` with no slash inside either component.
This relates the adapter's parent set to the prefix test in `footprint`
without a general correctness premise about string splitting. It adds
no executable admission rule.

`OneDir.planned` derives the cache bindings, distinct names, write
packet and four phase lists. The [interpreter](../../../tools/sqlar-lean/adapter.py)
implements these phases as follows.

1. After the read transaction closes, split each key and reject empty,
   dot and dot-dot components. Lean member admission already excludes
   these. Collect all top-level names and all proper parents. Add
   each selected directory to the parent set. Check top-level names
   for sidecar reservation and occupancy without following symlinks.
   Here the only top-level key is `d`. All checks precede creation.
2. Create the directory set in ascending name order at 0700. Every
   child's parent and the explicit row contribute the **same** key, so
   there is one mkdir and no additional implicit directory.
3. Sort the packet stably by whether its cached data is text. All
   selected entries have sort key false. The directory iteration does
   no file write. Each child is installed in snapshot order using the
   existing exclusive create, byte write, flush, chmod, timestamp
   setting and readback sequence.
4. Intersect the directory set with the selected names. Finalize these
   directories in reverse name order. Here only `d` gets the archived
   low nine permission bits, then its archived mtime and timestamp
   readback. Child creation can change directory mtime before this step.

If only `d/leaf` is selected, `d` is implicit even when the archive
contains a row for it. The interpreter leaves it at 0700 with no
specified mtime, matching the fallback in `install`. The process
matrix checks this adjacent case. The directory theorem requires the
parent itself to be selected.

| Modeled stopping point | Directory | Children |
|---|---|---|
| Occupied or reserved top-level name, or failure before mkdir | Unchanged | Unchanged |
| First child write or flush fails | 0700, mtime unspecified | First file has a decoded byte prefix at 0600, all later children absent |
| Directory chmod fails | 0700, mtime unspecified | All match the functional install |
| Directory timestamp or readback fails | Archived permission bits, mtime unspecified | All match the functional install |
| Finalization succeeds | Matches the functional install | All match the functional install |

`OneDir.success` gives equality with `install fs p.write` as a function.
The proof shows that every key in the functional footprint is selected.
Each selected key has its exact `Member.node`, and every other modeled
key retains its original value. The premises
include `Fresh` for the entire footprint and an unreserved top-level
name. Freshness alone does not authorize a reserved sidecar name.
These failure rows cover only the indicated stopping points.
`OneDir.success` assumes installation through the last metadata
readback. It makes no inference from a process exit code.
`FlatFiles.completion` applies unchanged to the resulting filesystem.
A caught installation error leaves visible effects in place with exit 1
and empty normal stdout.

In addition to the file premises above, assume private stable directory
resolution, atomic mkdir or failure without creation, initial 0700
permissions without ACL interference, and faithful reopening of that
same directory for metadata. A child's creation may change the pending
directory's unobserved timestamp. Finalizing the directory must preserve
child nodes. The observation excludes access through a directory after
restrictive permissions have been applied. Nested directories and links
are outside this profile.

## Implicit parents in regular trees

The [parent lemmas](../../../Silmaril/Apps/Sqlar/Thms.lean) use the same
decoder, planner, packet, `OneDir.phases` and `OneDir.run`. For a
successful live extraction, `Parents.planned` identifies the write list
with the filtered archive and proves the
[layout](../../../Silmaril/Apps/Sqlar/Parents.lean) from the decoded
cache. Every selected member must be a directory or regular file.
[`Parents.admitted_spelling`](../../../Silmaril/Apps/Sqlar/Thms.lean#L487)
derives `Spelling` from the existing `relative` check in every member.
The [proof](../../../Silmaril/Proofs/Apps/Sqlar/Spelling.lean)
splits the character list into slash-free pieces that rejoin exactly.
The [legacy splitter inverse](../../../Silmaril/Formats/Hive/PartitionPath/Thms.lean#L48)
identifies these pieces with `name.splitOn "/"`. The list is always
nonempty. Admission also rules out empty, `.` and `..` components.

For any such spelling, `parent_iff` proves that the adapter model's joins
of proper initial segments are exactly the literal slash prefixes tested
by `footprint`. The archive tree rule excludes a selected file at any
such prefix. This gives the following laws, independent of insertion
order and of how many siblings contribute the same parent.

| Phase | Keys and order |
|---|---|
| Preflight | Exactly the slash-free keys in the footprint. Check occupancy and sidecar reservation for all of them before creation. No preflight order is assumed. |
| mkdir | Exactly the footprint minus selected files, each once in ascending name order. An ancestor precedes its descendants. |
| File installation | The selected regular files in snapshot order, each once. Directory iterations do no write. |
| Finalization | Exactly the selected directory rows, each once in reverse name order. A selected descendant precedes its selected ancestors. |

The planner chooses keys and sends no reservation list. Python derives
the names in `Parents.sidecars` from the archive basename. For example,
selecting `tree.db-wal/x` from `tree.db` blocks the **whole** batch,
even without a row named `tree.db-wal`. Selecting `d/tree.db-wal/x`
checks `d` at preflight. A row for an unselected parent supplies no
metadata, even when present in the cache. `implicit_iff` identifies
the mkdir keys skipped during finalization with the footprint outside
the selected names.

Given the derived layout, a fresh footprint and successful preflight,
`success` proves that the completed filesystem equals `install fs p.write`.
Each implicit parent stays at 0700 with unspecified mtime. On a
`first_write_error`, **all** directories have already been created
at 0700, including parents of later files. Only the first file can
have a byte prefix at 0600. All keys outside that file and the
directory set retain their prior values.

The same private, stable host and completion premises apply. In
particular, Unicode spelling, splitting and ordering must agree
between the host and the model. Basename resolution, directory
operations and the fidelity of the SQL snapshot remain trusted.
The proof assumes a fresh footprint separately from the top-level
check. It does not derive descendant vacancy from a stat call.

### Interrupted directory finalization

The [metadata loop](../../../Silmaril/Apps/Sqlar/DirLoop.lean) starts
after preflight, all mkdir operations and the entire file phase succeed.
It uses the reverse name list in `OneDir.phases`. The
[adapter](../../../tools/sqlar-lean/adapter.py) reopens each directory,
calls `fchmod`, sets its timestamp, checks it with `fstat` and closes
the descriptor. An exception stops the loop. The host supplies the
failing name and progress as a model observation. The CLI receives no
record of partial progress.

`DirLoop.stop_at` reduces replay on `before ++ key :: after` to the
completed fold over `before` and one metadata step at `key`.
`interrupted` requires this split of the **actual** finalization list.
The layout from `Parents.planned` supplies uniqueness, membership
and the current directory's cache binding. Under the same freshness
and host premises, the result has the following properties.

| Keys or stopping point | Modeled result |
|---|---|
| Completed predecessors | Full planned directory nodes, including mtime |
| Current directory, chmod refused | 0700, mtime unspecified |
| Current directory, timestamp setting or readback failed | Archived low nine permission bits, mtime unspecified |
| Current directory, error after successful readback | Full planned node |
| Remaining selected directories | Unchanged from the end of the file phase, at 0700 |
| Implicit parents | Never finalized, at 0700 with unspecified mtime |
| Files and all other keys outside the loop | Unchanged from the end of the file phase and equal to the functional install |

Assume an all-or-nothing chmod, faithful timestamp readback and
stable resolution of each descriptor to its distinct key. An
unspecified mtime can include a host value changed or clamped before
readback failed. The model observes file nodes independently of access
through the final directory permissions.

`uninterrupted` agrees with the completed `OneDir.run` for any
finalization list. `singleton` also agrees at a failed step when
there is just one explicit directory. Applying a uniform failure
stage to several rows would incorrectly update the suffix.

`DirLoop.completion` uses `FlatFiles.report` and assumes a clean
zero reply rules out an interrupted install. An interruption or
missing/nonzero reply gives status 1 and empty normal stdout.
After full installation, a caught stdout error can instead leave
a byte prefix. Neither path changes the installed state. A status
of 1 does not identify the failed phase, directory or syscall.
Failures during mkdir or a later file write in a nested tree remain
outside this theorem, as do links, hostile resolution races,
publication and durability.

## One symbolic link

The [link profile](../../../Silmaril/Apps/Sqlar/OneLink.lean) selects
exactly one symbolic link and regular files with the same `Spelling`
premise as the parent lemmas. Nested names and implicit directories are
allowed. No explicit directory is selected. This bounds the theorem
without changing executable admission.

`link_frame` finds the canonical header in the accepted snapshot.
The tag is `text`, the size is −1, both payload lengths are zero and
the header, member and cache contain the same target string. Member
admission requires a nonempty printable target of at most 4095 UTF-8
bytes. Extraction also requires `relative target`, using the same
component checks as member names. The planner joins the link's parent
components with the literal target and requires a selected regular
file at that key. For example, `d/a` with target `sub/b` requires
`d/sub/b`. The stored link text remains `sub/b`.

`unsafe_target` gives a planner error even for a preview if either
target condition fails. `parent_refusal` rules out a link with any
descendant in the archive, independently of selection. Together
these checks exclude using the link as a parent or following a chain
of archive links to find a target.

`planned` derives the live write packet, cache bindings and phase
lists. Preflight covers all top-level components. The mkdir set is
exactly the implicit parents, each created once at 0700. Python
stably sorts by whether cached data is text. The regular files come
first in snapshot order and the link comes last, regardless of its
position in the packet or verbose output. The finalization list is
empty. `prior` uses the existing mkdir and file folds up to this
last iteration.

| Stage | Visible state |
|---|---|
| Planner refusal or blocked preflight | No creation |
| Link creation refused after the file phase | Files and implicit parents persist. The fresh link key stays absent. |
| Link created, timestamp setting or readback failed | Exact link text persists with unspecified mtime |
| Successful readback | Exact link text and archived mtime. Link permissions are unspecified. |

The [adapter](../../../tools/sqlar-lean/adapter.py) calls
`os.symlink(target, leaf, dir_fd=parent)` without unlinking an
existing entry. `exclusive` models refusal to replace any occupied
key. Both `utime` and `stat` use `follow_symlinks=False` relative
to the parent descriptor. There is no link chmod. The CLI does not
read back the link text or the target's bytes after creation.

After all regular files succeed, `replay` proves that the distinct
target already has its full planned node and retains it at every
link stage. All other keys outside the link agree with the functional
install. Successful link metadata gives equality of the entire modeled
filesystem with `install fs p.write`. `completion` uses the same
interpreter reply and stdout contract. Under faithful completion, a
failed link step exits 1 with empty normal stdout. A later failure can
leave the whole tree installed.

In addition to the existing fresh, private, stable destination and
cache premises, assume faithful UTF-8 transport and path resolution,
atomic non-replacing symlink creation and genuinely non-following
metadata operations on the same link. Target preservation means
equality of content, permissions and mtime at its modeled key.
Access times, kernel name resolution, hostile races, publication and
durability are outside the result. Progress is a host observation.

### One link with selected directories

The [mixed profile](../../../Silmaril/Apps/Sqlar/MixedLink.lean)
also permits selected directory rows. It uses the same path, cache,
freshness and host premises as the one-link and directory results.
`MixedLink.planned` derives the phase lists from the decoded archive
and live plan. Shared parents are created once, the link is last
among non-directory writes and only selected directories are
finalized. `Parents.order` applies to the same lists. The previous
`OneLink.planned` and `replay` specialize the mixed proofs to an
empty finalization list.

After preflight, mkdir and successful regular file installation,
`handoff` gives the state at the end of the link step. On link
success this is `pending`, the functional install with every key
on the finalization list still at 0700 with unspecified mtime.
On link creation or timestamp failure, `link_failure` bypasses
the entire directory loop. The target retains its full node and
all created directories remain private.

`interrupted` applies the same directory prefix law as
`DirLoop.interrupted` to the state established by link success.
Every completed predecessor agrees with the functional install.
The current directory has the stage-specific `DirLoop.visible`
node. The suffix stays private. Every key outside the loop retains
its state at entry, including the link with confirmed mtime, the
regular target and all implicit parents. `success` proves equality
with `install fs p.write` at every key. `completion` uses the
existing report function and faithful reply premise for both phases.
The interpreter sends no intermediate acknowledgement.

Here link success means the whole link iteration returned. An error
closing its parent descriptor after link readback but before entering
the directory loop is outside the three modeled link stages.
The mixed theorem also excludes earlier mkdir or file failures,
multiple links, hostile races, publication and durability.

## Ordered directory creation

The [mkdir model](../../../Silmaril/Apps/Sqlar/MkdirLoop.lean) uses
the same layout as `LinkLoop.planned`. The
[adapter](../../../tools/sqlar-lean/adapter.py#L138-L181) collects
all proper parents of the selected keys and the selected directories
themselves. It checks every top-level name before the first mkdir.
`MkdirLoop.blocked` gives the initial state on blocked preflight.
For the loop, assume successful preflight and a fresh footprint.

`layout` identifies the ascending, duplicate-free list with the
footprint excluding selected file and link keys. Shared parents
appear once. An unselected directory used as a parent is implicit.
`parents_before` puts every proper parent of the current key in the
completed prefix, even when the current directory is itself implicit.

Each iteration opens the parent, calls `os.mkdir` at 0700 and
[closes the parent](../../../tools/sqlar-lean/adapter.py#L24-L38)
before advancing. For any first stop in the actual list,
`interrupted` gives the following state.

| Keys | Visible state |
|---|---|
| Completed predecessors | Directories at 0700, mtime unspecified |
| Current key on parent lookup or mkdir refusal before creation | Absent |
| Current key on parent-close error after creation | Directory at 0700, mtime unspecified |
| Remaining directories and all selected files and links | Absent |
| Keys outside the mkdir list | Unchanged |

`stopped` derives the layout from the accepted call, decoded archive
and live plan. The error carries the partial VFS through any subsequent
continuation without calling it. No file, link or finalization phase
runs, even if a close error leaves the **last** directory present.
Under faithful failure reporting the CLI exits 1 with empty normal
stdout. The named stop and progress are host observations.

On success, `handoff` returns the original `OneDir.mkdir` fold.
Running the successful regular-file fold from this state gives
`LinkLoop.prior`. The shared rule `FlatFiles.visits_prefix` concerns
only visit order. File and directory effects remain separate.

These results retain the private, stable host, cache and spelling
premises. They assume exclusive directory creation or refusal without
creation and effective mode 0700 under umask 077. Parent metadata
changes outside the modeled fields, path resolution, races,
publication and durability are outside the proof. This slice does
not cover failures in the subsequent mixed member loop.

## Non-link member visits

After all mkdir iterations return, the
[adapter](../../../tools/sqlar-lean/adapter.py#L178-L197) visits the
write packet in stable order by whether the cached data is text.
`MemberLoop.planned` starts with the accepted arguments, archive
frames and live plan. It derives a duplicate-free initial segment
containing **both** selected directories and regular files in
snapshot order. Only links follow it. Repeating or reversing
selectors leaves that order unchanged for the same selection.

A selected directory row opens and closes its **parent**. Its NULL
data takes neither write branch. `directory_visit` proves the
iteration leaves the modeled filesystem unchanged. An implicit
parent has no selected row. A descriptor error at a selected row
can stop the loop between files.

The [model](../../../Silmaril/Apps/Sqlar/MemberLoop.lean) reuses
`FlatFiles.visits_prefix` and `OneFile.steps`. The shared per-file
law requires a vacant key and admitted file contents. Here vacancy
follows from the fresh footprint, mkdir layout and distinct visits.
The single-component guard in `OneFile.trace` applies only to the
flat model. The mixed model uses the existing `OneDir.file` step.

For a first stop at a regular file, `Fault.progress` selects the
corresponding `FlatFiles.visible` node.

| First failure | Current regular file |
|---|---|
| Parent lookup or exclusive create refused | Absent |
| Wrapping the newly opened descriptor with `fdopen` failed | Empty at 0600 |
| Write, short-write check or flush failed | Visible prefix of decoded bytes at 0600 |
| Chmod refused after flush | Complete bytes at 0600 |
| Timestamp setting or readback failed | Complete bytes and archived low nine permission bits |
| File or parent close failed after successful readback | Complete planned node including mtime |

Only the last row confirms mtime. The host supplies the visible
prefix length after any buffered cleanup. A secondary close error
during unwinding does not imply that metadata succeeded. At a
directory row only parent lookup and close apply.

`interrupted` handles any split of the actual list into completed
visits, the current key and the suffix. It preserves every earlier
file node. All later files and all links are absent. All directories,
including those for unvisited files, remain at 0700 with unspecified
mtime. `stopped` carries the error past any continuation, even if
the current file is complete. Links and finalization are skipped.
A missing or nonzero reply gives exit 1 and empty normal stdout.

On return, `handoff` composes with `MkdirLoop.run` and gives
exactly `LinkLoop.prior`. Only a **completed** fold can omit the
directory visits without losing possible stops. The same
[filesystem premises](#filesystem-premises) apply. The host supplies
the first stopping key and progress. The completion record
contains no failure details.

## Ordered symbolic links

The [link loop](../../../Silmaril/Apps/Sqlar/LinkLoop.lean) starts after
successful preflight, mkdir and all non-link iterations, including
opening and closing the parent of each selected directory row.
It reuses the private, stable host, path spelling, cache, freshness
and non-following metadata premises above. There is no separate link protocol.

`LinkLoop.planned` starts with accepted live extraction arguments,
the initial archive frames, admission and the plan with no sources.
The packet and verbose lines follow the selection in snapshot order.
The adapter sorts the packet stably by whether cached data is text.
Removing the directory iterations leaves the regular keys followed by
the link keys, each in snapshot order. `selected_links` identifies the
latter with the ordered selection of link members. Each link points
directly to a selected regular file at a different key. Several
links may share that file. No link can be an archive ancestor.

`initial` derives a state with all links absent, regular nodes complete
and created directories private. For any split of the actual link list
into predecessors, current key and suffix, `interrupted` proves the
completed prefix followed by exactly one `OneLink.place` step. The
predecessors have their planned nodes, the suffix remains absent and
all non-link keys retain their state. This includes every regular
target, with its bytes, permissions and mtime. All directories remain
at 0700 with unspecified mtime.

| First stop at the current key | Visible link node |
|---|---|
| Creation refused | Absent |
| Non-following timestamp setting or readback failed | Exact target text, mtime unconfirmed |
| Parent descriptor close failed after readback | Exact target text and confirmed archived mtime |

The stop must name a key in the loop. It is a host observation, with
no record of the failed visit. A stop with progress `.installed` still
skips **all** directory finalization, even at the last link. Link
permissions remain unspecified.

On return, `handoff` establishes `MixedLink.pending` for the next
phase. The same nodes can be present after a final close error.
`directory_stop` applies the existing reverse metadata prefix
law and preserves every installed link and file. `no_links` and
`singleton` recover the earlier runs on their common stages.
`completion` derives the layout from the accepted call and archive
frames. Completed effects agree with `install fs p.write` at every
key even if completion or stdout subsequently fails. Under faithful
completion, an effect stop gives exit 1 with empty normal stdout.
Exit 0 gives the full planned stdout and filesystem. A caught output
failure can leave any byte prefix, as in `FlatFiles.completion`.

The results exclude earlier mkdir or file failures, hostile resolution
races, publication and crash durability. They do not prove that Python
or the OS implements the modeled steps.

## From both snapshots to one extraction plan

The [driver](../../../tools/sqlar-lean/SqlarLean.lean#L19-L29)
decodes the archive envelope and body and admits the frames in order.
It then [checks the source snapshot, plans and sends the effects](../../../tools/sqlar-lean/SqlarLean.lean#L47-L66).
The [pure composition](../../../Silmaril/Apps/Sqlar/Handoff.lean)
`Handoff.prepare?` models these same calls on the two received
envelope/body pairs. It forgets error messages. The live driver still
calls the constituent functions, with IO and early refusals between them.

For extraction, [`prepare_iff`](../../../Silmaril/Apps/Sqlar/Thms.lean#L1133-L1163)
derives the empty source result and the exact decode, admission and
plan equalities used by `Receipt.replay`. For a live plan, `planned`
accounts for both complete snapshots. The ordered archive retains
decoded content and stored values. Its cache equals the logical frame
cache at every key. The receipt dictionary contains every archive
name in wire order, even when only a subset is selected. The write
list, JSON effect value, output lines and completion schedule all
follow from this same archive. Normalization does not sort the
frames or renumber selected rows.

`reference_iff` allows an independent admitted tree to stand in for
that archive exactly when the two [typed projections](../../../Silmaril/Formats/Sqlite/Sqlar/Native/Defs.lean)
agree in order on name, mode, mtime, size and stored data. This
includes the exact compressed BLOB. The proof uses the native column
inverse within the tree bound and uniqueness of content for a valid
row. A permutation alone need not preserve dictionary indices.

The [helper](../../../tools/sqlar-lean/adapter.py#L218-L240) supplies the
ordered SQL rows, transmits the frames and retains its own cache.
For a file Lean checks either equality of stored and raw bytes or
decompression to the raw bytes. It cannot detect a self-consistent
substitution of both. SQL ordering and completeness, fidelity of the
pipe to that transaction and equality of the helper's retained data
to the received frames remain host premises. A matching completion
record reports phase keys and cannot detect different payloads.

The [offline harness](../../../tests/formats/sqlar/Handoff.lean)
replays [disposable captures](../../../tests/formats/sqlar/check.py#L820-L898)
against `Native.read?` on stable fixtures admitted by both readers.
Native image, catalog and compressed-input restrictions remain
[specific to that reader](sqlar-native.md#admission-and-trust).
Extraction performs no live image comparison and has no additional
admission or transport requirements.

## Extraction from an accepted packet

[`Extraction.replay`](../../../Silmaril/Apps/Sqlar/Thms.lean#L1038)
equates the [composed run](../../../Silmaril/Apps/Sqlar/Extraction.lean)
with `expected` at the outcome computed by `first`. Equality covers
the whole modeled VFS, exit status and normal stdout bytes. Status
zero is equivalent to the success outcome under the premises below.

The theorem assumes accepted live extraction arguments, successful
decoding and admission of the initial frames, an empty source list,
a successful plan and spelling, now implied by member validity. It derives
the selected rows and exact packet with no SQL edits. For the
[interpreter](../../../tools/sqlar-lean/adapter.py#L233-L260), the
start boundary assumes faithful delivery, successful read-transaction
completion and entry to top-level preflight. An empty write packet
skips installation and has empty phase lists. Usage, decode and
planning refusals occur earlier. A transaction, root-open or stat
error before preflight can finish is outside this theorem.

The modeled preflight checks existing and reserved top-level names.
A blocked check needs no freshness premise. A passing check **requires**
a fresh footprint. Each reached loop must either return or have a
host-observed first stopping key and progress. `Valid` requires that
key in the actual phase list and restricts a selected-directory
member fault to parent open or close. Later observations are ignored.

| First outcome | Modeled filesystem | Exit and normal stdout |
|---|---|---|
| Blocked preflight | Original VFS | 1, empty |
| Mkdir | Completed private directories and the indicated current step | 1, empty |
| Non-link member | All mkdir effects, completed member prefix and current file or directory visit | 1, empty |
| Link | Complete regular files, private directories, completed link prefix and current link step | 1, empty |
| Directory finalization | All files and links installed, completed reverse metadata prefix and current directory step | 1, empty |
| Missing or nonzero completion after all effects | Full functional install | 1, empty |
| Caught stdout write or flush error after clean zero | Full functional install | 1, indicated byte prefix |
| Success | Full functional install | 0, exact planned stdout |

For a key stop, `before` computes the strict prefix from the phase
list. The proof uses the mkdir and member error results, the member
handoff to `LinkLoop.prior`, the link prefix and handoff to
`MixedLink.pending`, and the directory prefix and success laws.
A close error can leave a full node while preventing the next phase.
Implicit directories are never finalized. Unspecified fields remain
unobserved as in the individual phase contracts.

`Extraction.replay` requires that a clean zero reply implies passing
preflight and no installation stop. The following refinement derives
this implication from checked bytes and a host contract for each
reported key. The converse is unnecessary. A lost reply, trailing
byte or error closing the root can leave a complete installation.
The first stopping phase still comes from host observations.

## Extraction completion record

The [driver](../../../tools/sqlar-lean/SqlarLean.lean#L41-L77) retains
the initial frames. For nonempty `p.write`, even in quiet mode, it reads
exactly the [schedule's extent](../../../Silmaril/Apps/Sqlar/Receipt.lean)
from the helper's stdout, checks the record, requires EOF, then waits
for exit zero before emitting the existing planned bytes. Missing,
invalid or trailing data and nonzero exit give status 1, a diagnostic
and empty normal stdout. A subsequent stdout error can expose a prefix.
Empty selections, previews, listing, edits and snapshot admission keep
their existing protocols. The embedded helper and driver build together.

The [helper](../../../tools/sqlar-lean/adapter.py#L138-L201) buffers the
passing preflight keys, then appends each visit **after** the iteration
and its descriptor closes return. Only after successful destination-root
close does it append the terminator and write the record. A close error
can leave a complete node without a returned visit.

| Field | Exact encoding |
|---|---|
| Header | Four ASCII bytes `SXI1` |
| Visits | One four-byte entry for each expected visit, without a peer-supplied count or size |
| Entry | Phase byte, unsigned big-endian 16-bit zero-based initial snapshot row index, one depth byte |
| Terminator | One zero byte |

Depth zero means the whole indexed name. Only tags 1 and 2 permit a
positive depth, strictly less than the component count. It denotes
that many initial slash-separated components. Several rows can
reference the same shared parent. Equality is on the decoded key.
Unknown tags, invalid indices and invalid depths fail.

| Tag | Required keys |
|---|---|
| 1 | All passing top names, sorted for transmission. The checks themselves run in set order. |
| 2 | Distinct implicit and explicit mkdir keys, ascending |
| 3 | All selected non-link members in packet order, including directory-only visits |
| 4 | Selected links in packet order |
| 5 | Selected directories in reverse lexical order |

`Receipt.check_iff` proves that the exact extent, header, terminator
and phase/key at **every** position characterize acceptance.
`extent_bound` proves a bound of `5 + 268 × selected rows` bytes.
Each selected row contributes at most 64 directories, one top name,
one member or link and one finalization. For 1,024 rows this bounds
the record by 274,437 bytes, plus a one-byte EOF probe. The bound
covers the wire read. Schedule construction can materialize many
prefixes and list deduplication can take quadratic time.

`Receipt.gate_iff` requires a matching record for a nonempty plan
and clean zero completion. It needs no honesty premise. For the
filesystem inference, `Receipt.Honest` requires that every decoded
preflight key actually passed and that no reported phase/key is a
stopping visit. `Receipt.replay` uses coverage and validity of the
first stop to derive passing preflight and no stop for a gated zero.
It then applies `Extraction.replay`. Empty schedules need no record
or honesty premise. Failure carries no checked progress information.

[`Receipt.replay_admitted`](../../../Silmaril/Apps/Sqlar/Thms.lean#L1106)
supplies `paths` to `Receipt.replay` from each selected member's
validity proof. It retains the freshness, first-stop validity and
honest-reporting premises and the same VFS, status and stdout
conclusions. Host agreement on name resolution remains a premise.

The proof concerns the pure checker used by the executable and the
modeled reply. It does not verify Python or the IO wrapper. A fabricated
matching record could pass. Faithful SQL values, retained cache, packet
delivery, recording after actual returns and root close, and filesystem
operations under the private-host premises remain trusted. This adds
no filesystem scan, path-race, publication or durability guarantee.

## Evidence and remaining work

```sh
make check CHECK_TARGETS='sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms +Silmaril.Apps.Sqlar.Thms'
bash tests/formats/sqlar/reference.sh --standalone
lake env lean -DwarningAsError=true tests/formats/sqlar/Spelling.lean
lake env leanchecker --fresh Silmaril.Apps.Sqlar.Thms
lake env leanchecker --fresh Silmaril.Cli.Spec.Sqlar.Thms
```

The [name proofs](../../../tests/formats/sqlar/Spelling.lean) check
admission of a 64-component Unicode directory, refusal at 65 and
refusal of empty or dot components at any position in a joined path.

The [matrix](../../../tests/formats/sqlar/check.py) compares mixed-table
archives with the [pinned references](../../../tests/formats/sqlar/reference.sh).
It checks missing-source failures (SQLite shell writes to stdout, Lean
to stderr), update skips, replacements and previews. The shell accepts
some repeated sources and a trigger that deletes unrelated rows without
changing SQLAR. Lean refuses those inputs. Test peers alter valid encoded
bytes, metadata, order or membership. The real interpreter is tested
with missing authorization and a failing stdout after commit. The
[independent peer](../../../tests/formats/sqlar/peer.py) also corrupts
envelopes, JSON, frame lengths, operand order and payloads. Process
tests check the refusal stage, status and output channels.

In disposable directories the matrix extracts one raw, compressed or
empty regular file at a time. The pinned shell restores mtime and
prefixes verbose names with its `-C` directory. Lean prints the member
name. The pinned standalone tool sets permissions and ignores mtime.
Only Lean receives unsafe names and existing targets in these tests.
A child file-size limit exercises a partial write. An unrepresentable
timestamp exercises failure after chmod.

Batch tests reverse and repeat selectors, block a later target at
preflight and fail during a later write and timestamp update. A wrapper
injects a nonzero exit or a trailing byte after the actual adapter
finishes. A separate file-size limit truncates verbose stdout after
installation. All output files are confined to disposable directories.

The [directory tests](../../../tests/formats/sqlar/check.py) pin two
differences from the [standalone extractor](https://sqlite.org/sqlar/file/sqlar.c?ci=4824e7389653a46fb628922182d732cf935a1c82).
With just `d`, standalone succeeds but leaves the directory mtime
unrestored. With `d/x` inserted before `d`, its query without
`ORDER BY` visits the child first on this fixture. It creates the
implicit parent, writes the child, then exits 1 trying to create the
explicit directory again. The pinned shell and Lean both succeed and
restore the directory mtime in both cases.
Lean also tests child-only selection, a partial first write and an
unrepresentable directory timestamp after all children are installed.

The nested cases select neither, either or both cached directories,
including an unrepresentable timestamp on an unselected directory.
Under the test umask 022, the pinned shell and standalone tool create
implicit parents at 0755. Lean uses 0700 as specified. The cases also
check a reserved implicit top, a 713-byte partial write with an empty
later parent and the interrupted inner finalization above.

In a second fixture the reverse order is `d/z`, `d/i/u`, `d`.
An out-of-range mtime at `d/i/u` leaves `d/z` complete and `d`
private. A Python audit hook separately injects a refusal just before
the current chmod. A stdout limit truncates the listing after full
finalization. Both files and the implicit `d/i` survive all three
failures. Post-readback close failure is modeled only.

The link fixture places a link before a compressed target in a nested
directory. Both the [shell](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/shell.c#L10503)
and [standalone extractor](https://sqlite.org/sqlar/file/sqlar.c?ci=4824e7389653a46fb628922182d732cf935a1c82)
preserve the target text but skip link mtime restoration on Linux.
The shell's verbose list omits the link. Both create a dangling
link when only that row is selected.
Lean refuses this selection. Tests also cover a link used as a parent,
an occupied dangling top-level entry, an injected link creation
refusal and real timestamp errors on the link or final regular file.
The file failure prevents link creation, as in `MemberLoop.stopped`.

The mixed regression selects `d/a` pointing to `i/u/file` and the
directories `d/z`, `d/i/u`, `d` in reverse finalization order.
`d/i` is implicit. Audit hooks inject link creation and second
directory chmod refusals. Out-of-range timestamps exercise real
errors on the link and second directory. All cases check target
and sibling bytes, modes and mtimes, visible directory and link
state, process status, output and unrelated tables.

The three-link variant reverses and repeats selectors. The order is
`d/0`, `d/a`, `d/b`, all targeting `i/u/file`. It exercises real
timestamp readback errors on the middle link and second directory.
It injects a refusal before middle-link creation, an exception
**after a successful parent close** at that link, a directory chmod
refusal and a trailing byte after full installation. Each case checks
the entire path set, confirmed metadata, bytes, process output and
unrelated tables. These are Lean CLI cases in the pinned suite.

The same mixed tree creates `d`, `d/i`, `d/i/u`, `d/z` in order.
An occupied top is a real preflight refusal. The tests inject a
refusal before mkdir at `d/i/u` and exceptions after successful
parent closes at `d/i/u` and `d/z`. They check exactly two, three
and four private directories respectively, no other nodes, exit 1,
empty stdout, diagnostics and unchanged logical database contents.

Adding a compressed `d/z/big` places the selected `d/z` row between
the first two files. A Linux file-size limit leaves 17,097 of 32,768
bytes at 0600. An out-of-range mtime fails readback after chmod.
The suite also injects a directory parent-open error, exclusive
create, descriptor wrapping and chmod refusals, and exceptions
after successful file or parent close. The last parent-close case
leaves all files complete. Every stop skips links and finalization.

The completion tests use identical six-row shell archives with and
without indexed `notes` and a `WITHOUT ROWID` table with a 12,000-byte
BLOB. Injecting exit zero before link creation must leave four exact
files, the directory at 0700, no link, status 1 and empty stdout.
Exiting during the last close or corrupting the returned bytes leaves
the complete tree. The tests pin the ordinary record, vary framing,
references and order, and inject a nonzero exit after a valid record.
They compare the logical schema and rows across each invocation.
SQLite's integrity check can read unrelated pages. These checks make
no whole-file byte equality claim.

The handoff tests reuse that pair and compare the captured snapshots,
effect line, stdout and receipt. Full selection uses nine visits.
Child-only extraction of `folder/zip` uses three visits and its
original row index 4. Changing only the raw copy of `folder/binary`
causes refusal before any effect packet or creation. Changing both
copies in transit passes admission and the same receipt. The helper
still installs its original bytes. Offline comparison detects exactly
one differing row and different planned contents. These are injected
transport faults. The logical schema and rows are checked after every
run, including the unrelated rows of the mixed fixture.

The remaining gap between the composed result and live execution is
the fidelity of the host observations and operations. SQL, Python,
OS calls, compilation and runtime behavior remain trusted.
