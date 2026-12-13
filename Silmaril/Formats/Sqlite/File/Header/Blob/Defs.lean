module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs
public import Silmaril.Prelude.Blob.Sized.Defs

/-! # Blob images of SQLite database file headers

Both raw and validated headers keep the entire wire image. The interpreted
`File.Header` alone forgets the magnitude of the incremental-vacuum word.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.File.Header.Raw

instance : Blob.Image Raw := Blob.imageOfBytes encode
instance : Blob.Bytes Raw := Blob.Bytes.ofFn encode
instance : Blob.Sized Raw := Blob.Sized.ofBytes 100 Raw.size

/-- Exact decoding with the ordinary database header admission rules. -/
def Validated.decode? (b : ByteArray) : Option Validated :=
  (Raw.decode? b).bind validate?

instance : Blob.Image Validated := Blob.imageOfBytes fun (h : Validated) => h.raw.encode
instance : Blob.Bytes Validated := Blob.Bytes.ofFn fun (h : Validated) => h.raw.encode
instance : Blob.Sized Validated := Blob.Sized.ofBytes 100 fun h => h.raw.size

end Silmaril.Formats.Sqlite.File.Header.Raw

namespace Silmaril.Blob

open Formats.Sqlite.File.Header.Raw (Validated)

universe u
variable {S : Type u} [Image S]

/-- Some byte image of `s` starts with the accepted database header `h`.
The remaining bytes are arbitrary, possibly empty. -/
class SQLiteHeader (s : S) (h : Validated) : Prop where
  witness : ∃ tail : Blob, IsImage s (append (toBlob h) tail)

namespace SQLiteHeader

/-- Inspect only the first 100 bytes. Exact decoding rejects a short extraction. -/
def read? [Bytes S] (s : S) : Option Validated :=
  Validated.decode? ((bytes s).extract 0 100)

/-- Opt in to interpreting a carrier by its possible validated headers. -/
scoped instance image : Silmaril.Image Validated S := ⟨SQLiteHeader⟩

end SQLiteHeader
end Silmaril.Blob
