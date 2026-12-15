module

public import Silmaril.Formats.Sqlite.File.Header.Blob.Defs
public import Silmaril.Prelude.Blob.Window.Defs

/-! # Bounded reads of SQLite database file headers -/

@[expose] public section
namespace Silmaril.Blob.SQLiteHeader

open Formats.Sqlite.File.Header (Raw)

/-- Inspect only offsets 0–99 relative to the window. Gaps there fail.
Unobserved bytes outside the header need no allocation or completion. -/
def readWindow? (w : Window) : Option Raw := do
  Raw.decode? (buffer (← w.read? ⟨0, 100⟩))

end Silmaril.Blob.SQLiteHeader
