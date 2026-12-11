# SQLite page roles, pointer maps and overflow

Build with `lake --wfail build +Silmaril.Formats.Sqlite.BTree.Wire.Roles.Checks`.
The [database file format](https://www.sqlite.org/fileformat.html) describes
the six classes represented by `File.PageRole`.

## Class membership

`RoleAt frame claims number role` is a predicate on addresses. It uses the
logical page count, header reservations and the existing typed ownership
claims. `partition` gives exactly one class per in-bounds address under
`Ownership.Exact`. `claimed_iff` ties each of the four owned classes to
a claim. Exactness alone is about the submitted claims. It cannot establish
that they came from the bytes.

`Snapshot.lean` specializes these results to the claims produced by
`Integrity.WholeImage`. Its snapshot contract and admission restrictions
still apply. The ordinary auto-vacuum fixture in `Checks.lean` has a
freelist leaf whose stale bytes decode as a b-tree page. No local read
assigns ownership.

## Local contracts

* [Overflow](https://www.sqlite.org/fileformat.html#cell_payload_overflow_pages)
  uses `Tree.overflowGeometry`. Given the remaining payload length,
  `OverflowAt` reads the four-byte link and the contributed bytes starting
  at offset 4. With usable size U ≥ 480 the capacity is U − 4. The last
  page has link zero and can be partially filled. `chain_iff` decomposes
  and reassembles `Overflow.ChainAt`. `readChain_iff` gives exactness
  with the logical page count as fuel. Chain validity supplies the
  continuation's range and distinctness. The local step does not.
* [Pointer maps](https://www.sqlite.org/fileformat.html#pointer_map_or_ptrmap_pages)
  exist when the header's largest root is nonzero. Maps start at page 2
  with stride ⌊U / 5⌋ + 1. A collision with the default lock-byte page
  moves that map forward by one page. `PointerAt` describes one live
  five-byte slot by its target address. Tags 1–5 denote root, free,
  first overflow, later overflow and b-tree child. The last four bytes
  give a big-endian parent. `pointer_iff` characterizes the existing
  reader. `bounded` and `map_role` prove the slot fits and its source
  is reserved. `snapshot_pointer` connects these bytes to the expected
  forest back-link. No validation of unused slots is required.

The format's geometric preconditions are supplied by `Ownership.Frame.Admitted`
and a parsed header with a one-byte reserve. Local reader equivalences also
hold for manually supplied images. They do not independently validate headers,
the ordering of roots before non-roots, all tree edges or the schema.
These are pure byte and claim contracts. They give no crash-recovery or
concurrent-host guarantees and change no CLI or admission behavior.
