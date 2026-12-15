module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Thms
public import Silmaril.Formats.Sqlite.File.Header.Integrity.Thms
public import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.Catalog.Header.Bridge

/-! Reuse the observed 100-byte header in catalog recognition. No page
geometry is required to obtain `seen` via `File.Header.Raw.read?_iff`.
The catalog relation checks the integrity header, UTF-8 and schema format.
See [SQLite file format §1.3](https://www.sqlite.org/fileformat.html#the_database_header). -/

public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

open File.Header (Raw)

variable {file : Bytes} {raw : Raw} {image : File.Image} {mode : Bool} {rows : Stored}

/-- An observed prefix fixes the only possible catalog header. The prefix
alone does not establish validity, a readable catalog or a page count. -/
theorem represents_iff_raw (seen : Raw.Observed (File.View.ofBytes file) raw) :
    Represents mode rows file ↔ RepresentsAt mode rows file raw.toIntegrity :=
  Proofs.Formats.Sqlite.Schema.Catalog.Header.represents_iff_raw seen

/-- The structural catalog class excludes fallback to a physical count,
even when the resulting logical count happens to equal the stale word. -/
theorem Represents.pageCountValid (hs : Represents mode rows file) (hp : File.parse? file = some image) :
    image.header.pageCountValid = true :=
  Proofs.Formats.Sqlite.Schema.Catalog.Header.valid_count hs hp

variable {L : Silmaril.SQLite.Relational.Resolved.Language} {resolve? : Resolver L} {s : Bound L}

/-- Parsing the same bytes supplies extent and logical page availability.
A current in-header count aligns the integrity header with the logical image.
This formulation permits additional physical pages hidden by the image. -/
theorem readSchema?_raw_image_iff (seen : Raw.Observed (File.View.ofBytes file) raw)
    (hp : File.parse? file = some image) (current : image.header.pageCountValid = true) :
    readSchema? resolve? mode raw.toIntegrity image.pageRead = some s ↔
      RepresentsSchema resolve? mode s raw.toIntegrity image.pageRead :=
  let aligned := Proofs.Formats.Sqlite.Schema.Catalog.Header.aligned seen hp current
  readSchema?_image_iff hp aligned.1 aligned.2

/-- Without trailing physical pages the bytes reader computes the same
stored rows. Interpretation uses the same resolver and observed format. -/
theorem readSchema?_raw_image_exact (seen : Raw.Observed (File.View.ofBytes file) raw)
    (hp : File.parse? file = some image) (current : image.header.pageCountValid = true)
    (exactCount : image.physicalPageCount = image.pageCount) :
    readSchema? resolve? mode raw.toIntegrity image.pageRead = some s ↔
      read? mode file = some s.1 ∧ resolve? raw.toIntegrity.schemaFormat s.1 = some s.2 :=
  Proofs.Formats.Sqlite.Schema.Catalog.Header.image_exact seen hp current exactCount

end Silmaril.Formats.Sqlite.Schema.Catalog
