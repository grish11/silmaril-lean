module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Schema.Catalog.Header.Thms
import Silmaril.Formats.Sqlite.File.Header.Paged.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Schema.Catalog.Header.Thms
meta import Silmaril.Formats.Sqlite.File.Header.Paged.Thms

/-! Stock clustered fixture and boundary checks. The altered copies below
are in-memory tests of count policy, not files written by SQLite. -/

namespace Silmaril.Formats.Sqlite.Schema.Catalog

private def file : Bytes := ⟨include_bytes "../Paged/data/clustered.db"⟩

private def check (bytes : Bytes) (physical : Nat) : Bool := Id.run do
  let some raw := File.Header.Raw.readFrom? (bytes.toList.take 100) 0 | return false
  let some image := File.parse? bytes | return false
  let some rows := read? true bytes | return false
  let lang : Silmaril.SQLite.Relational.Resolved.Language :=
    ⟨fun _ => Empty, Empty.elim, Empty, Empty.elim, fun _ => Empty⟩
  let resolve? := inline? lang [⟨"k", .strict .int, none, false⟩]
  let some result := readSchema? resolve? true raw.toIntegrity image.pageRead | return false
  return result.1 == rows && raw.toIntegrity.encoding == 1 &&
    image.header.pageCountValid && image.pageCount == 2 && image.physicalPageCount == physical &&
    (image.pageRead 3).isNone

#guard check file 2
#guard check (Bytes.ofList (file.toList ++ List.replicate 512 0)) 3

-- A stale count can numerically agree with the effective count.
private def stale : Bytes := ⟨file.data.set! 92 1⟩
#guard (File.parse? stale).any fun image =>
  !image.header.pageCountValid && image.header.rawPageCount == image.pageCount
#guard (read? false stale).isNone

-- A complete page 1 cannot attest to the existence of page 2.
private def short : Bytes := Bytes.ofList (file.toList.take 512)
#guard (File.Header.readPageOne? 512 (PageRead.Source.pages 512 short)).isSome
#guard (File.parse? short).isNone
#guard (read? false short).isNone

end Silmaril.Formats.Sqlite.Schema.Catalog
