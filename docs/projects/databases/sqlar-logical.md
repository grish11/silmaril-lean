# Logical SQLAR commands

[Spec](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Spec.lean) relates a
normalized command and its observations to a typed result. The
[reference evaluator](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Eval.lean)
runs without a database, file access or subprocess. Neither module imports the
other. Both use the [value types and primitive predicates](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Defs.lean).
The [existing CLI](sqlar.md) and [native reader](sqlar-native.md) are unchanged.

## Inputs and coverage

`Input.cmd` is the existing SQLAR `Request`. `archive` contains the five
[SQLAR columns](https://sqlite.org/sqlar.html) per member, including the exact
stored BLOB, TEXT or NULL. The caller supplies typed values after storage-class
and UTF-8 checks. A missing table or unreadable database is outside this input
domain. Rowids, page layout, unrelated tables and journals have no representation.

`fs` is the finite tree beneath the chosen source or destination root.
`reserved` lists forbidden top-level destination names, such as the archive's
sidecar names. A host adapter must supply a faithful snapshot with unique
relative keys and no children below files or links. The core does not validate
the initial filesystem or follow links. It can operate on an empty tree.

| Operation | Standalone | Shell | Logical result or deferred behavior |
|---|---|---|---|
| List | `-l` | `-t` | `listed` contains the selected rows, including metadata for verbose rendering. |
| Extract | `-x` | `-x` | `extracted` contains selected names and the resulting tree of decoded values. |
| Remove | `-d` | `-r` | `removed` contains deleted rows and the complete remaining archive. Requires selectors. |
| Create | — | `-c` | Unsupported. Would replace the archive from sources. |
| Insert | Default | `-i` | Unsupported. Would replace matching names from sources. |
| Update | — | `-u` | Unsupported. Would skip sources with unchanged name, mode and mtime. |

Absent state fields mean the corresponding input is unchanged. Dry-run list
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

## Ordering and extraction

Archive-derived sequences use ascending Lean string order by name. Duplicate
keys and children below non-directories are conflicts. Selection preserves this
order regardless of operand order or overlap. Removal preserves all five values
of every surviving row. Extraction appends explicit nodes in this order to the
unchanged input sequence. The checker compares the entire representation.

`lookup` interprets omitted ancestors as directories with permissions 0700 and
unspecified mtime. Explicit files and directories retain the low nine mode bits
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
5. `unsafeLink` for extraction, then `occupied` for a reserved or existing
   destination root when applying the extraction.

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
eval l i = out ↔ Spec l i out
check l i out = true ↔ Spec l i out
```

`Reads` requires a row-by-row witness. `Action` specifies the possible
effects and policy errors. `eval_iff` and `check_iff` hold for every input
and profile. `deterministic` gives uniqueness. `limit_iff` characterizes
resource rejection. `spec_relax` and `eval_relax` preserve the entire outcome
when every previously permitted quantity is still permitted and the original
outcome was different from `.error .limit`. A limit rejection may disappear.
`supported_member_iff` proves agreement with existing row validity for members
of inputs within the supported caps. This is a row-level compatibility result.

For implementation search, freeze the types, primitives, `Spec` and checker.
Give a candidate `Limits → Input → Result` the same observations and check
its whole output with `check l i`. The checker recomputes the reference result.
Keep timeouts, crashes and host errors separate from candidate answers. The
[fixtures](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Checks.lean) exercise
ordinary and rejected inputs. The proof obligation for a replacement is
`∀ l i, Spec l i (candidate l i)`. Agreement on fixtures alone is insufficient.
