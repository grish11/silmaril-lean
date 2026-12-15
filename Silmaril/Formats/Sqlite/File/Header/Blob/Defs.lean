module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs
public import Silmaril.Prelude.Blob.Sized.Defs
public import Silmaril.Prelude.Header.Defs
import Silmaril.Prelude.Header.Thms

/-! # Blob images of SQLite database file headers

Both raw and validated headers keep the entire wire image. The interpreted
`File.Header` alone forgets the magnitude of the incremental-vacuum word.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.File.Header.Raw

instance : Image Raw Raw := Image.ofFn id
instance : Canon Raw Raw := Canon.ofFn id

instance : Blob.Image Raw := Blob.imageOfBytes encode
instance : Blob.Bytes Raw := Blob.Bytes.ofFn encode
instance : Blob.Sized Raw := Blob.Sized.ofBytes 100 Raw.size

/-- Admission by the existing file header parser. No page or whole-file checks. -/
def Valid (r : Raw) : Prop := r.project?.isSome

instance (r : Raw) : Decidable r.Valid := inferInstanceAs (Decidable (r.project?.isSome = true))

/-- Attach the existing interpretation without changing any wire byte. -/
def Validated.ofValid (r : Raw) (ok : r.Valid) : Validated :=
  ⟨r, r.project?.get ok, (Option.some_get _).symm⟩

instance : Image Raw Validated := Image.ofFn Validated.raw
instance : Canon Raw Validated := Canon.ofFn Validated.raw

/-- Exact decoding with the ordinary database header admission rules. -/
def Validated.decode? (b : ByteArray) : Option Validated :=
  (Raw.decode? b).bind validate?

instance : Blob.Image Validated := Blob.imageOfBytes fun (h : Validated) => h.raw.encode
instance : Blob.Bytes Validated := Blob.Bytes.ofFn fun (h : Validated) => h.raw.encode
instance : Blob.Sized Validated := Blob.Sized.ofBytes 100 fun h => h.raw.size

instance : Silmaril.Header.Faithful Raw where
  injective := by
    rintro ⟨⟨a⟩, _⟩ ⟨⟨b⟩, _⟩ e
    have eq : a = b := by simpa using (show Blob.ofBytes a = Blob.ofBytes b from e)
    cases eq; rfl

instance : Silmaril.Header.Specific Raw Raw := Silmaril.Header.Specific.ofBlobEq fun _ => rfl
instance : Silmaril.Header.Specific Raw Validated := Silmaril.Header.Specific.ofBlobEq fun _ => rfl

end Silmaril.Formats.Sqlite.File.Header.Raw

namespace Silmaril.Blob

open Formats.Sqlite.File.Header (Raw)
open Formats.Sqlite.File.Header.Raw (Validated)

universe u v
variable {S : Type u} [Image S] {H : Type v} [Silmaril.Image Raw H]

/-- Some byte image of `s` starts with some raw header image of `h`.
Neither a byte interpretation of `H` nor admission by SQLite is required. -/
class SQLiteHeader (s : S) (h : H) : Prop where
  witness : ∃ r : Raw, Silmaril.IsImage h r ∧ Read (segment ⟨0, 100⟩) s r

/-- Whole headers. The two sets of images correspond exactly under raw encoding. -/
abbrev SQLiteHeaders (H : Type v) [Silmaril.Image Raw H] [Image H] :=
  Header.Images Raw H

/-- Whole headers with a computable unique raw image for each state. -/
abbrev SpecificSQLiteHeader (H : Type v) [Silmaril.Image Raw H] [Image H] [Silmaril.Canon Raw H] :=
  Header.Specific Raw H

namespace SpecificSQLiteHeader

variable [Image H] [Silmaril.Canon Raw H] [SpecificSQLiteHeader H]

abbrev raw (h : H) : Raw := Header.project Raw h

/-- All 23 slots, including magic and expansion, at their exact wire widths. -/
abbrev slot (h : H) (f : Raw.Field) : Vector UInt8 f.width :=
  Header.field Raw (fun r => r.slot f) h

/-- Unsigned big-endian wire value. No sentinel, sign or Boolean conversion. -/
abbrev value (h : H) (f : Raw.Field) : Nat := Header.field Raw (fun r => r.value f) h

/-- The interpreted fields, only when the database header parser accepts them. -/
abbrev project? (h : H) : Option Formats.Sqlite.File.Header := Header.field Raw Raw.project? h

end SpecificSQLiteHeader

namespace SQLiteHeader

/-- Extract the 100-byte prefix, retaining malformed headers. -/
def readRaw? [Bytes S] (s : S) : Option Raw :=
  Raw.decode? ((bytes s).extract 0 100)

/-- Apply the file header parser to the same prefix. -/
def read? [Bytes S] (s : S) : Option Validated :=
  (readRaw? s).bind Raw.validate?

/-- Opt in to interpreting a carrier by its possible validated prefixes. -/
scoped instance image : Silmaril.Image Validated S := ⟨SQLiteHeader⟩

end SQLiteHeader
end Silmaril.Blob
