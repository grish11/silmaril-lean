module

public import Silmaril.Formats.Sqlite.File.Header.Blob.Window.Defs
public import Silmaril.Formats.Sqlite.File.Header.Blob.Thms
public import Silmaril.Prelude.Blob.Window.Thms

public section
namespace Silmaril.Blob.SQLiteHeader

open Formats.Sqlite.File.Header (Raw)

theorem readWindow?_iff (w : Window) (r : Raw) :
    readWindow? w = some r ↔ w.read? ⟨0, 100⟩ = some r.bytes.toList := by
  simp [readWindow?, Option.bind_eq_some_iff, Raw.decode?_iff, buffer, Raw.encode,
    ByteArray.ext_iff, ← Array.toList_inj, Formats.Bytes.toList]

theorem readWindow?_eq_some_iff (w : Window) (r : Raw) :
    readWindow? w = some r ↔ 100 ≤ w.span.length ∧
      ∀ i < 100, w.lookup (w.span.start + i) = r.encode[i]? := by
  rw [readWindow?_iff, Window.read?]
  simp [Span.Fits, Span.stop, PageRead.readExact?_eq_some_iff, PageRead.ByteSource.byte?,
    Formats.Bytes.toList, Raw.encode, show r.bytes.data.size = 100 from r.size]; intro _; rfl

/-- A successful bounded read determines the prefix of every possible image. -/
theorem readBoth_window {w : Window} {r : Raw} (e : readWindow? w = some r) :
    ReadBoth (segment ⟨0, 100⟩) w r :=
  let seen := Window.readBoth ((readWindow?_iff _ _).1 e)
  ⟨fun b hb => (readAt_iff r.canonImage).2
    ((readAt_iff (Bytes.spec _)).1 (seen.1 b hb)), seen.2⟩

/-- The tail can still be multivalued. -/
theorem iff_mem_window {H : Type _} [Silmaril.Image Raw H] {h : H} {w : Window} {r : Raw}
    (e : readWindow? w = some r) : SQLiteHeader w h ↔ Silmaril.IsImage h r :=
  iff_mem_of_readBoth (readBoth_window e)

end Silmaril.Blob.SQLiteHeader
