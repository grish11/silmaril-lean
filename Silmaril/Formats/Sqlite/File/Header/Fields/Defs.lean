module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs

/-! # Fields of the SQLite database file header

The order follows [SQLite §1.3](https://www.sqlite.org/fileformat.html#the_database_header).
Offsets and sizes come directly from the layout used by `Raw.slot`.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw.Field

def all : List Field :=
  [.magic, .pageSize, .writeVersion, .readVersion, .reserved, .maxPayload, .minPayload,
   .leafPayload, .changeCounter, .pageCount, .freelistTrunk, .freelistCount, .schemaCookie,
   .schemaFormat, .cacheSize, .largestRoot, .encoding, .userVersion, .incrementalVacuum,
   .applicationId, .expansion, .versionValidFor, .sqliteVersion]

def span (f : Field) : Span := ⟨f.offset, f.width⟩

/-- The 23 (byte offset, size) pairs, including the reserved expansion space. -/
def rows : List Span := all.map span

end Silmaril.Formats.Sqlite.File.Header.Raw.Field
