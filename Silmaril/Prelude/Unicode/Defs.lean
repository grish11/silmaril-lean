module

public import Silmaril.Prelude.Framing.Thms
public import Init.Data.String.Defs

/-! # Byte interpretations of Unicode scalars -/

@[expose] public section

namespace Silmaril.Blob

/-- A scalar encoded as UTF-8, as in a plain string. -/
structure UTF8 where
  char : Char
  deriving DecidableEq, Repr

/-- A scalar encoded as UTF-16LE. U+FEFF is data. No BOM is inserted or removed. -/
structure UTF16 where
  char : Char
  deriving DecidableEq, Repr

/-- A scalar encoded as UTF-32LE, with the same BOM policy as UTF-16LE. -/
structure UTF32 where
  char : Char
  deriving DecidableEq, Repr

/-- Explicit little-endian names share the original scalar types and instances. -/
abbrev UTF16LE := UTF16
abbrev UTF32LE := UTF32
abbrev UTF16LE.mk := UTF16.mk
abbrev UTF32LE.mk := UTF32.mk

/-- Big-endian code units with the same BOM policy as UTF-16LE. -/
structure UTF16BE where
  char : Char
  deriving DecidableEq, Repr

/-- A scalar encoded as UTF-32BE. U+FEFF is data. -/
structure UTF32BE where
  char : Char
  deriving DecidableEq, Repr

def utf8Bytes (c : Char) : ByteArray := (String.singleton c).toUTF8

/-- Byte order applies to each code unit independently. The high surrogate always comes first. -/
def UTF16.encodeWith (unit : UInt16 → ByteArray) (c : Char) : ByteArray :=
  let v := c.toNat
  if v < 0x10000 then unit (UInt16.ofNat v)
  else
    let k := v - 0x10000
    unit (UInt16.ofNat (0xD800 + k / 0x400)) ++ unit (UInt16.ofNat (0xDC00 + k % 0x400))

def UTF16.encode (x : UTF16) : ByteArray := UTF16.encodeWith uint16Bytes x.char
def UTF32.encode (x : UTF32) : ByteArray := uint32Bytes x.char.val

def UTF16BE.unitBytes (u : UInt16) : ByteArray := ⟨#[(u >>> 8).toUInt8, u.toUInt8]⟩
def UTF16BE.encode (x : UTF16BE) : ByteArray := UTF16.encodeWith unitBytes x.char
def UTF32BE.encode (x : UTF32BE) : ByteArray :=
  let u := x.char.val
  ⟨#[(u >>> 24).toUInt8, (u >>> 16).toUInt8, (u >>> 8).toUInt8, u.toUInt8]⟩

/-- The Rust scalar value, stored as a little-endian unsigned 32-bit word. -/
def charBytes (c : Char) : ByteArray := uint32Bytes c.val

def UTF8.encode (x : UTF8) : ByteArray := utf8Bytes x.char

instance : Image Char := imageOfBytes charBytes
instance : Bytes Char := Bytes.ofFn charBytes
instance : Sized Char := Sized.ofBytes 4 (fun _ => rfl)
instance : Image UTF8 := imageOfBytes UTF8.encode
instance : Bytes UTF8 := Bytes.ofFn UTF8.encode
instance : Image String := imageOfBytes String.toUTF8
instance : Bytes String := Bytes.ofFn String.toUTF8
instance : DynSized String := DynSized.ofBytes

-- Opt in with `open scoped Silmaril.Blob`. These agree by reduction with
-- the scoped TextDecoder string monoid without importing its category theory.
scoped instance (priority := low) : Mul String := ⟨(· ++ ·)⟩
scoped instance (priority := low) : One String := ⟨""⟩
scoped instance : EmptyCollection String := ⟨""⟩

instance : Image UTF16 := imageOfBytes UTF16.encode
instance : Bytes UTF16 := Bytes.ofFn UTF16.encode
instance : Image UTF32 := imageOfBytes UTF32.encode
instance : Bytes UTF32 := Bytes.ofFn UTF32.encode
instance : Sized UTF32 := Sized.ofBytes 4 (fun _ => rfl)

instance : Image UTF16BE := imageOfBytes UTF16BE.encode
instance : Bytes UTF16BE := Bytes.ofFn UTF16BE.encode
instance : Image UTF32BE := imageOfBytes UTF32BE.encode
instance : Bytes UTF32BE := Bytes.ofFn UTF32BE.encode
instance : Sized UTF32BE := Sized.ofBytes 4 (fun _ => rfl)

/-- Text indexed by its scalar carrier. The index occupies no storage. -/
structure EncodedString {C : Type} (wrap : Char → C) where
  text : String
  deriving DecidableEq, Repr

abbrev UTF16LEString := EncodedString UTF16LE.mk
abbrev UTF16BEString := EncodedString UTF16BE.mk
abbrev UTF32LEString := EncodedString UTF32LE.mk
abbrev UTF32BEString := EncodedString UTF32BE.mk

abbrev UTF16LEString.mk (s : String) : UTF16LEString := ⟨s⟩
abbrev UTF16BEString.mk (s : String) : UTF16BEString := ⟨s⟩
abbrev UTF32LEString.mk (s : String) : UTF32LEString := ⟨s⟩
abbrev UTF32BEString.mk (s : String) : UTF32BEString := ⟨s⟩

namespace EncodedString

variable {C : Type} {wrap : Char → C}

def scalars (s : EncodedString wrap) : List C := s.text.toList.map wrap

instance : Append (EncodedString wrap) := ⟨fun s t => ⟨s.text ++ t.text⟩⟩
instance : Mul (EncodedString wrap) := ⟨(· ++ ·)⟩
instance : EmptyCollection (EncodedString wrap) := ⟨⟨""⟩⟩
instance : One (EncodedString wrap) := ⟨∅⟩

variable [Image C] [Bytes C]

def encode (s : EncodedString wrap) : ByteArray := sequenceBytes s.scalars

instance : Image (EncodedString wrap) := imageOfBytes encode
instance : Bytes (EncodedString wrap) := Bytes.ofFn encode

end EncodedString
end Silmaril.Blob
