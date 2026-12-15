module

public import Silmaril.Formats.Unicode.UTF16.Defs
public import Silmaril.Formats.Unicode.UTF32.Defs
public import Silmaril.Prelude.Unicode.Thms

public section
namespace Silmaril.Proofs.Formats.Unicode.Framing

open Silmaril.Formats.Unicode
open Silmaril.Formats.Utf16 (Endian)

private theorem unit16 (u : UInt16) :
    Blob.uint16Bytes u = (Silmaril.Formats.Utf16.unitBytes .little u).toByteArray ∧
    Blob.UTF16BE.unitBytes u = (Silmaril.Formats.Utf16.unitBytes .big u).toByteArray := by
  have lo : u.toUInt8 = UInt8.ofNat (u.toNat % 256) := by
    apply UInt8.toNat_inj.1
    simp
  have hi : (u >>> 8).toUInt8 = UInt8.ofNat (u.toNat / 256) := by
    apply UInt8.toNat_inj.1
    simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [Blob.uint16Bytes, Blob.UTF16BE.unitBytes, lo, hi]
  exact ⟨rfl, rfl⟩

private theorem unit32 (c : Char) :
    Blob.uint32Bytes c.val = (UTF32.unitBytes .little c.val).toByteArray ∧
    (Blob.UTF32BE.mk c).encode = (UTF32.unitBytes .big c.val).toByteArray := by
  let u := c.val
  have lo : u.toUInt8 = UInt8.ofNat (u.toNat % 256) := by
    apply UInt8.toNat_inj.1
    simp
  have sh (k : UInt32) : (u >>> k).toUInt8 = UInt8.ofNat (u.toNat / 2^(k.toNat % 32) % 256) := by
    apply UInt8.toNat_inj.1
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  dsimp only [Blob.uint32Bytes, Blob.UTF32BE.encode]
  dsimp only [u] at lo sh
  rw [lo, sh, sh, sh]
  exact ⟨rfl, rfl⟩

variable {C : Type} [Blob.Image C] [Blob.Bytes C]

private theorem sequence16 (e : Endian) (wrap : Char → C) (unit : UInt16 → ByteArray)
    (enc : ∀ c, Blob.bytes (wrap c) = Blob.UTF16.encodeWith unit c)
    (hu : ∀ u, unit u = (Silmaril.Formats.Utf16.unitBytes e u).toByteArray) (cs : List Char) :
    Blob.sequenceBytes (cs.map wrap) = (UTF16.encodeBytes e cs).toByteArray := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change Blob.bytes (wrap c) ++ Blob.sequenceBytes (cs.map wrap) = _
    rw [ih, enc]
    simp only [UTF16.encodeBytes, UTF16.encodeChars, List.flatMap_cons,
      Silmaril.Formats.Utf16.serialize, List.flatMap_append, List.toByteArray_append]
    congr 1
    dsimp only [Blob.UTF16.encodeWith, UTF16.encodeChar, UTF16.encodeNat]
    split <;> simp [hu, List.toByteArray_append]

private theorem sequence32 (e : Endian) (wrap : Char → C)
    (enc : ∀ c, Blob.bytes (wrap c) = (UTF32.unitBytes e c.val).toByteArray) (cs : List Char) :
    Blob.sequenceBytes (cs.map wrap) = (UTF32.encodeBytes e cs).toByteArray := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change Blob.bytes (wrap c) ++ Blob.sequenceBytes (cs.map wrap) = _
    rw [ih, enc]
    simp [UTF32.encodeBytes, UTF32.serialize, UTF32.encodeChars,
      UTF32.encodeChar, List.toByteArray_append]

theorem text16 (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF16.mk) = (UTF16.encodeBytes .little cs).toByteArray :=
  sequence16 .little Blob.UTF16.mk Blob.uint16Bytes (fun _ => rfl) (fun u => (unit16 u).1) cs

theorem text16be (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF16BE.mk) = (UTF16.encodeBytes .big cs).toByteArray :=
  sequence16 .big Blob.UTF16BE.mk Blob.UTF16BE.unitBytes (fun _ => rfl) (fun u => (unit16 u).2) cs

theorem text32 (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF32.mk) = (UTF32.encodeBytes .little cs).toByteArray :=
  sequence32 .little Blob.UTF32.mk (fun c => (unit32 c).1) cs

theorem text32be (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF32BE.mk) = (UTF32.encodeBytes .big cs).toByteArray :=
  sequence32 .big Blob.UTF32BE.mk (fun c => (unit32 c).2) cs

end Silmaril.Proofs.Formats.Unicode.Framing
