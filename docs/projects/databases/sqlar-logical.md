# Logical SQLAR commands

[Spec](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Spec.lean) relates a
normalized command and its observations to a typed result. The
[reference evaluator](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Eval.lean)
runs without a database, file access or subprocess. Neither module imports the
other. Both use the [value types and primitive predicates](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Defs.lean).
The [existing CLI](sqlar.md) and [native reader](sqlar-native.md) are unchanged.

## Inputs and coverage

Both interfaces take the syntax `q : Request` and an immutable collection
`o : Observations` as separate arguments. `o.archive` contains the five
[SQLAR columns](https://sqlite.org/sqlar.html) per member, including the exact
stored BLOB, TEXT or NULL. The caller supplies typed values after storage-class
and UTF-8 checks. A missing table or unreadable database is outside this input
domain. Rowids, page layout, unrelated tables and journals have no representation.

| Operation | Standalone | Shell | Logical result or deferred behavior |
|---|---|---|---|
| List | `-l` | `-t` | `listed` contains the selected rows, including metadata for verbose rendering. |
| Extract | `-x` | `-x` | `extracted` contains selected names and a proposed tree of decoded writes. |
| Remove | `-d` | `-r` | `removed` contains deleted rows and the proposed remaining archive. Requires selectors. |
| Create | — | `-c` | Unsupported. Would replace the archive from sources. |
| Insert | Default | `-i` | Unsupported. Would replace matching names from sources. |
| Update | — | `-u` | Unsupported. Would skip sources with unchanged name, mode and mtime. |

All results leave the input observations unchanged. Dry-run list
returns the ordinary listing. Dry-run extract and remove return `preview` with
selected names and no changes. Preview checks selected links for extract and
skips destination freshness. A pure error has no effects.

Standalone uses glob selection. Shell requires a direct match per selector and
also matches descendants, with the existing byte-counted prefix rule on text.
The caller supplies the dialect, glob flag and normalized selectors, including
shell trailing-slash removal. An empty selector list selects all for list and
extract. Verbosity only affects rendering. Argument validation, help, archive
and root paths, no-compress, native routing, stdout and exit codes are outside
the relation. Source traversal and compression choices for additions are deferred.

## Evidence for one invocation

List, remove and all previews need only the **complete** logical archive,
including unselected rows. A partial archive is outside the input domain.
Extraction also needs explicit vacancy for every selected top-level destination
name. An empty selection needs no destination facts. No supported command
needs a source scan or complete directory listing.

Filesystem observations are partial, relative to the chosen root. Missing
evidence means **unknown**.

| Collection | Meaning of one fact |
|---|---|
| `present` | Path `p` has node `n`, including its content and observed metadata. |
| `reserved` | The top-level name is forbidden, for example an archive sidecar. |
| `vacant` | The top-level name was observed absent **and** unreserved. |

For example, extracting `more/note` requires `"more"` in `vacant`. An empty
`present` list or a negative lookup of just `more/note` is insufficient.
Presence of `more/other` blocks extraction. Positive evidence of occupation
takes precedence even if the caller also claims vacancy.

`Stable o v` is the validity assumption for interpreting the facts against a
family of logical input views `v : Fin (steps + 1) → View`. At every step,
the archive equals `o.archive`, every positive path lookup yields the same
node (including bytes, link target, permissions and mtime), and every vacancy
and reservation fact holds. The tree must satisfy root closure at each step.
If a top-level path is absent, every path below it is absent. Unobserved
paths may vary subject to these conditions.

This is a specification boundary. The pure evaluator and checker cannot
establish that the host provides a snapshot or prevents concurrent changes.
They consume only the supplied facts. Applying a proposal to a host is a
separate operation outside the modeled invocation.

## Ordering and extraction

Archive-derived sequences use ascending Lean string order by name. Duplicate
keys and children below non-directories are conflicts. Selection preserves this
order regardless of operand order or overlap. Removal preserves all five values
of every surviving row. Extraction returns just the proposed nodes in this
order, without copying observed paths. The checker compares the entire result.

In the output tree only, `lookupWrite` interprets omitted ancestors as
directories with permissions 0700 and unspecified mtime. Explicit files and directories retain the low nine mode bits
and mtime. Links retain target and mtime with unspecified permissions. Each
selected link must resolve from its parent directly to a selected file via a
safe relative target. Each selected top-level component must be absent, even
as an implicit directory or dangling link, and unreserved.

## Limits and failures

`Limits` assigns each resource an inclusive `some n` or `none` for no
specification cap. `supported` models the adapter's logical limits of 1024
members, 16 MiB total decoded bytes, 4095 UTF-8 bytes per path or link text,
64 components per path and 255 bytes per component. Path bounds apply to
member names, selectors and selected extraction link targets. `nativeListing`
adds the native projection's 16 KiB cap per shorter BLOB. Physical SQLite
admission and native operation availability are separate. `unlimited` removes
all six caps. SQL integer widths, path syntax and link policy still apply.

The first applicable error wins, in the following order.

1. `unsupported` for additions.
2. `limit` if any budget is exceeded. The total charges the sum of positive
   declared sizes over the entire archive before decoding.
3. `invalidMember` for invalid metadata, unsafe names or undecodable payloads,
   even on rows outside the selection.
4. `conflict` for incompatible archive paths, then `badSelector` for invalid
   or required-but-missing selectors.
5. `unsafeLink` for extraction, including preview.
6. For extraction outside preview, `occupied` if any selected root is known
   reserved or present, then `insufficientObservations` if any lacks explicit
   vacancy evidence.

These are logical outcomes with a distinct resource rejection. Report host
failures in an outer result such as `Except HostFailure Result`. A host may
fail after partial installation or commit. The core makes no rollback claim.

## Decompression boundary

Equal-length BLOBs are raw, including empty files. A shorter BLOB must decode
to exactly the declared size. The relation uses the existing
[`fileData`](../../../Silmaril/Formats/Sqlite/Sqlar/Defs.lean) predicate.
The evaluator calls the [Lean zlib decoder](../../../Silmaril/Formats/Compression/Zlib/Basic.lean)
and checks the actual size. The decoder checks framing, trailer and checksum.
No decoded bytes are supplied by the caller.

Both sides depend on this codec primitive. Correspondence does **not** prove
[RFC 1950](https://www.rfc-editor.org/rfc/rfc1950) or
[RFC 1951](https://www.rfc-editor.org/rfc/rfc1951) conformance. A false
declared size can understate actual inflation. The decoder can allocate the
full expansion before rejection. Use trusted fixtures or independently bound
execution when testing untrusted inputs. No profile guarantees bounded memory
or time.

## Verification and implementation search

Use the pinned repository toolchain from the root.

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Sqlar.Logical.Thms +Silmaril.Formats.Sqlite.Sqlar.Logical.Checks'
lake env leanchecker --fresh Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
```

The [theorem header](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Thms.lean)
exposes the following contract in `Silmaril.Formats.Sqlite.Sqlar.Logical`.

```lean
eval l q o = out ↔ Spec l q o out
check l q o out = true ↔ Spec l q o out
```

`Reads` requires a row-by-row witness. `Action` specifies the possible
effects and policy errors. `eval_iff` and `check_iff` hold for every input
and profile. `deterministic` gives uniqueness. `limit_iff` characterizes
resource rejection. `spec_relax` and `eval_relax` preserve the entire outcome
when every previously permitted quantity is still permitted and the original
outcome was different from `.error .limit`. A limit rejection may disappear.
`supported_member_iff` proves agreement with existing row validity for members
of inputs within the supported caps. This is a row-level compatibility result.

`archive_suffices` proves that filesystem evidence cannot affect list, remove
or previews. `extract_vacant` proves that each proposed write has explicit
vacancy evidence. Given `Stable o v`, `extract_fresh` proves that the whole
subtree under each such root is absent and the root unreserved at every step.
The unconditional correspondence theorems concern agreement on supplied facts.
The freshness theorem uses the additional lifetime assumption.

For implementation search, freeze the types, primitives, `Spec` and checker.
Give a candidate of type `Limits → Request → Observations → Result` the same
command and facts. Check its whole output with `check l q o`, which recomputes
the reference result.
Keep timeouts, crashes and host errors separate from candidate answers. The
[fixtures](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Checks.lean) exercise
ordinary and rejected inputs. The proof obligation for a replacement is
`∀ l q o, Spec l q o (candidate l q o)`. Agreement on fixtures alone is insufficient.
