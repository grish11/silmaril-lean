# SQLite page-local b-tree profile

Read [SQLite file format §1.6](https://www.sqlite.org/fileformat.html#b_tree_pages)
alongside `Defs.lean`. Build the public contracts and ordinary SQLite fixture
checks with `lake --wfail build +Silmaril.Formats.Sqlite.BTree.Wire.Local.Checks`.

## Representation and reader

`File.View` holds raw bytes. The existing `Wire.PageView` is the pre-AST.
`Framed` states field equations for it, including pointer order and the same
logical leaf or interior decoder used by wire tree assembly. The byte, varint,
cell, local payload and logical decoders are shared primitives in this contract.

`Page frame number` contains the unchanged view, the ordered freeblock spans
and erased evidence. `Located` packages the indices with the data.
`Page.classify` splits by the existing `PageKind` into four refinements.
`p.view.forget` is the existing logical projection. All offsets are relative
to the **storage page**. The file header occupies 100 bytes on page one only.
The b-tree header adds 8 bytes on leaves or 12 on interiors. The two-byte
pointer array follows. The content-start sentinel 0 denotes 65536. Space
checks and cell reads stop at the usable boundary. The view retains the tail.

`unchecked_iff` and `wire_iff` characterize both existing readers.
`projected_iff` gives both directions of the refined read relation on arbitrary
views. `readImage_iff` gives the adapter to the image reader used by
`Wire.Tree` for already refined pages. `Page.reread` ties every inhabitant
to its backing bytes. `Page.freeblocks_layout` exposes the byte links,
bounds and ordering proved by `File.Freeblocks`.

## Optional fragment profile

[Space/Defs.lean](Space/Defs.lean) computes the positions of individual
fragments. Opt in to `Page.DocumentedSpace` for the additional §1.6
requirements on their lengths and the position of the first freeblock.
`Page.space_partition` and `Page.space_nodup` give unique coverage of each
byte of the content area by a cell, freeblock or fragment. This extra pass
sorts the extents and checks the partition with `File.Freeblocks.covers`.
It is independent of admission. Two stock SQLite fixtures pass the aggregate
check but fail this profile. Run
`lake --wfail build +Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Checks`.

## Scope

Only the header's page size, one-byte reserve and auto-vacuum flag
(nonzero largest root), plus the effective page count, affect the frame
checks. `Frame.Admitted` enforces legal sizes, at least 480 usable bytes and
SQLite's page-count limit. The number must be in range and neither a lock
page nor a pointer map. Links must also avoid page one and the current page.
The caller of `read?` supplies a full page and the frame. `readImage?` uses
`Image.page?` to bind the source and offset. Neither authenticates the file
header or assigns an owner.

`Layout` uses `Rowid.checkSpace`, as does `Integrity.WholeImage.pageCovered`.
This profile checks aggregate gap length against the fragment count (at most
60), separation of successive freeblocks and the sorted extents. It does
not separately require every gap to be at most three bytes or a cell before
the first freeblock. The freeblock walk is repeated to retain its spans.
The wire reader's cell restrictions still apply, including its limits on
payload-length varints. Completeness is relative to these checks.

An empty leaf still requires root context. This layer permits an empty
interior only on page one. Tree reachability, multi-page cycles, overflow
reconstruction, key order and ownership remain separate obligations.
A failed refinement is no database verdict. Existing consumers and their
admission policies are unchanged. No pager, WAL, crash or host claim follows.

## Image and coverage bridge

The optional `Coverage.lean` proves `available_iff` against the canonical
`File.Header.ValidGeometry`. On a parsed image, `parsed_available_iff`
reduces availability to logical page access and the absence of a reservation.
`image_source` and `image_pageRead` identify the full and usable views and
the corresponding full-page byte observation.

For tree evidence with the same address, tag, header and ordered cell
extents, `covered_iff` reduces WholeImage's coverage check to one
condition. An empty page must be the root. The theorem does not establish
that the partial tree assembler produced matching evidence. The fixture
checks exercise these premises on assembled table and index pages.
