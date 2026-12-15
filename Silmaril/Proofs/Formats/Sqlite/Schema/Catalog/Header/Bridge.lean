module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Thms
public import Silmaril.Formats.Sqlite.File.Header.Integrity.Thms
import Silmaril.Formats.Sqlite.File.Header.Count.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.Catalog.Header

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Schema.Catalog
open Silmaril.Formats.Sqlite.File.Header (Raw)

variable {file : Bytes} {raw : Raw} {image : File.Image} {mode : Bool} {rows : Stored}

theorem represents_iff_raw (seen : Raw.Observed (File.View.ofBytes file) raw) :
    Represents mode rows file ↔ RepresentsAt mode rows file raw.toIntegrity := by
  refine ⟨?_, fun hs => ⟨raw.toIntegrity, hs⟩⟩
  rintro ⟨h, hs⟩
  obtain ⟨_, ht, _⟩ := hs.2.2.2
  have eq := ((Raw.headerAt_iff file raw h seen).mp ht.scope.headerAt).2.2
  exact eq ▸ hs

theorem valid_count (hs : Represents mode rows file) (hp : File.parse? file = some image) :
    image.header.pageCountValid = true := by
  obtain ⟨h, _, _, _, _, ht, _⟩ := hs
  have parsed := ((File.parse?_counts_iff file image).mp hp).2.1
  obtain ⟨_, _, change, count, _, _, valid⟩ :=
    Raw.headerAt_agrees file h image.header ht.scope.headerAt parsed
  have pos := ht.scope.geometry.nonempty
  simp [File.Header.pageCountValid, ← count, ← change, ← valid, ht.scope.pageCount, Nat.ne_of_gt pos]

theorem aligned (seen : Raw.Observed (File.View.ofBytes file) raw)
    (hp : File.parse? file = some image) (current : image.header.pageCountValid = true) :
    image.header.pageSize = raw.toIntegrity.pageSize ∧ image.pageCount = raw.toIntegrity.pageCount := by
  obtain ⟨_, parsed, counts⟩ := (File.parse?_counts_iff file image).mp hp
  have wire := Raw.headerAt_of_parseHeader? file raw image.header seen parsed
  obtain ⟨size, _, _, count, _⟩ := Raw.headerAt_agrees file raw.toIntegrity image.header wire parsed
  refine ⟨size.symm, ?_⟩
  simpa [File.Header.effectiveCount, current, count] using counts.2.2.1

variable {L : Silmaril.SQLite.Relational.Resolved.Language} {resolve? : Resolver L} {s : Bound L}

theorem image_exact (seen : Raw.Observed (File.View.ofBytes file) raw)
    (hp : File.parse? file = some image) (current : image.header.pageCountValid = true)
    (exactCount : image.physicalPageCount = image.pageCount) :
    readSchema? resolve? mode raw.toIntegrity image.pageRead = some s ↔
      read? mode file = some s.1 ∧ resolve? raw.toIntegrity.schemaFormat s.1 = some s.2 := by
  obtain ⟨size, count⟩ := aligned seen hp current
  obtain ⟨source, _, counts⟩ := (File.parse?_counts_iff file image).mp hp
  have extent : image.source.length = raw.toIntegrity.logicalLength := by
    rw [← source, counts.2.1, exactCount, count, size, Integrity.Header.logicalLength]
  rw [readSchema?_image_exact hp size count extent, ← source, readAt?_iff, read?_iff,
    represents_iff_raw seen]

end Silmaril.Proofs.Formats.Sqlite.Schema.Catalog.Header
