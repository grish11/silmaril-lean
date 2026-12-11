# From SQLite rooted replay to page coverage

Build with `lake --wfail build +Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Checks`.
This optional layer imports the [rooted image relation](../../../Rooted/Image)
and [local coverage bridge](../Coverage.lean). Neither depends on this layer.

`local_witness` recovers the local read, address, kind, header, logical page
and ordered cell spans of a checked annotation. `observed` transfers the
full storage page to an equivalent `PageRead`. The header and frame are
already supplied. Raw header bootstrap remains independent of page size.

`covered_iff` reduces WholeImage coverage of the annotation to the condition
that an empty page must be the root. `profile` restricts the shared
`Rooted.ImagePageAt` envelope to a supplied tree claim and coverage.
`profile_spec` proves soundness and completeness of the corresponding
guards on the existing reference replay. Replay can materialize all payloads
on a page. The theorem imposes no resource budget.

Under `Ownership.Exact`, `profile_role` places the address in the b-tree
class. Claim provenance remains essential. In the stock auto-vacuum fixture,
a freelist leaf passes both replay and coverage. The claim guard excludes
it and also prevents assigning a page to the wrong root.

These pure contracts concern [SQLite pages and overflow](https://www.sqlite.org/fileformat.html#b_tree_pages).
They give no guarantee that the partial assembler produces a checked
candidate, that the claims were derived from this image, or that the
caller selected a transaction-visible snapshot.
