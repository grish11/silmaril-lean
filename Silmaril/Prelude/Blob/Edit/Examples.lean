module

import Silmaril.Prelude.Blob.Edit.Thms
meta import Silmaril.Prelude.Blob.Edit.Defs

namespace Silmaril.Blob

private meta def buf : ByteArray := ⟨#[1, 2, 3, 4]⟩

#guard truncateBytes buf 2 == ⟨#[1, 2]⟩
#guard truncateBytes buf (2 ^ 80) == buf
#guard resizeBytes buf 0 == ByteArray.empty
#guard resizeBytes buf 2 == ⟨#[1, 2]⟩
#guard resizeBytes buf 6 == ⟨#[1, 2, 3, 4, 0, 0]⟩
#guard resizeBytes (resizeBytes buf 2) 4 != resizeBytes buf 4

-- Overlap in both directions and an identical range.
#guard memmove? buf ⟨0, 3⟩ 1 == some ⟨#[1, 1, 2, 3]⟩
#guard memmove? buf ⟨1, 3⟩ 0 == some ⟨#[2, 3, 4, 4]⟩
#guard memmove? buf ⟨1, 2⟩ 1 == some buf
#guard memcpyWithin? buf ⟨0, 3⟩ 1 == none
#guard memcpyWithin? buf ⟨1, 3⟩ 0 == none
#guard memcpyWithin? buf ⟨1, 2⟩ 1 == none
#guard memcpyWithin? buf ⟨0, 2⟩ 2 == some ⟨#[1, 2, 1, 2]⟩

-- Separate coordinate spaces may contain the same data.
#guard memcpy? buf ⟨0, 3⟩ buf 1 == some ⟨#[1, 1, 2, 3]⟩
#guard memcpy? ⟨#[7, 8]⟩ ⟨0, 2⟩ buf 1 == some ⟨#[1, 7, 8, 4]⟩
#guard memmove? buf ⟨3, 2⟩ 0 == none
#guard memmove? buf ⟨0, 2⟩ 3 == none
#guard memcpyWithin? buf ⟨4, 0⟩ 4 == some buf
#guard memmove? buf ⟨5, 0⟩ 4 == none
#guard memmove? buf ⟨4, 0⟩ 5 == none

-- The stored size suffices to check bounds on an abstract carrier.
#guard ((toKnownBlob buf).fixed.slice? ⟨4, 0⟩).isSome
#guard ((toKnownBlob buf).fixed.slice? ⟨5, 0⟩).isNone
#guard ((toKnownBlob buf).fixed.memmove? ⟨0, 3⟩ 1).isSome
#guard ((toKnownBlob buf).fixed.memcpyWithin? ⟨0, 3⟩ 1).isNone
#guard ((toKnownBlob buf).fixed.memcpy? ⟨0, 3⟩ (FinBlob.zero 2) 0).isNone

example (a : FinBlob 4) :
    ReadBoth (segment ⟨1, 3⟩) (a.memmove ⟨0, 3⟩ 1 (by decide) (by decide))
      (a.slice ⟨0, 3⟩ (by decide)) :=
  FinBlob.readBoth_memcpy a ⟨0, 3⟩ a 1 (by decide) (by decide)

example (a : FinBlob 4) : (a.resize 8).resize 4 = a :=
  (FinBlob.resize_resize a 8 4 (by decide)).trans (FinBlob.resize_self a)

end Silmaril.Blob
