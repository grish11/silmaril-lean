# Linux proc pagemap observations

Import `Silmaril.Formats.Linux.Pagemap`. The API lives in the namespace of the
same name.

- Use `WordCapture.whole bytes fileOffset` for a complete buffer, or supply a
  `WordWindow` to select a span within it. File offsets and selected lengths
  must be multiples of eight. Pass the producer's byte order and use
  well-formed `KBytes` with correct length caches.
- Call `ProcFile.pagemap.parseList`, `ProcFile.kpageflags.parseTree`,
  `ProcFile.kpagecount.parseMap`, or `ProcFile.kpagecgroup.lookup` with the
  byte order and capture. Each of the four selectors supports all these
  views. List and tree tables use absolute record indices. The Option-map
  and direct lookup accept a `VirtualPage` for pagemap or a `PFN` for the
  other files. Direct lookup validates the window and reads only the
  requested record. The ABI spells the cgroup path `/proc/kpagecgroup`.
- Use `PageTableState.parse` to join files. Supply the PID, base page shift,
  byte order, and pagemap `Context` in `PageTableCapture.metadata`. The
  context applies to every pagemap window. Use UFFD mode `.unknown` when
  the mode varies across VMAs or is unknown. Use `metadata.virtualPage`
  to query by virtual byte address.

Each source accepts multiple disjoint windows at independent origins. Supply
each list in increasing offset order with every window starting at or after
the previous window's end. Empty windows must obey that rule and cover no
keys. Overlap or out-of-order input fails with the file and ordering error.
After parsing, queries binary-search a source's window array and index into at
most one dense record array. Storage is proportional to the captured windows
and records, including for large gaps.

`lookupPage` returns `none` for an uncaptured virtual page. A captured zero
word returns its raw record and unmapped interpretation. Each page contains the
raw entry, its interpretation or error, and an optional physical backlink.
Only a disclosed present PFN supplies that backlink, including PFN zero.
`lookupPhysical` and the individual `lookupKPage*` methods accept PFNs
directly. Every physical source independently reports `.observed record`,
`.outOfWindow`, `.uncaptured`, or `.unavailable` (for example, if
`CONFIG_MEMCG` is disabled). An empty captured source is out of window for
every PFN. Zero words and opaque flag bits are retained. Use `.toOption`
when the reason for absence can be discarded.

The result describes proc samples. Different files or windows may have been
read at different times. Virtual aliases can share a PFN key and the joined
sample establishes no unique inverse mapping. The API covers supplied
pagemap and kpage record bytes only. Proc I/O, atomic snapshots, in-memory
page tables, and underlying page bytes are outside this model. Linux's
`PAGEMAP_SCAN` ioctl is a separate interface.
[Linux pagemap guide](https://docs.kernel.org/admin-guide/mm/pagemap.html)

See [Entry](Entry.md) for the pagemap interpretation profiles and
[KPage](KPage.lean) for PFN record semantics. [Examples](Examples.lean)
checks worked KBytes captures by kernel reduction. Build the public API and
fixtures with `lake build --wfail +Silmaril.Formats.Linux.Pagemap +Silmaril.Formats.Linux.Pagemap.Examples`.
