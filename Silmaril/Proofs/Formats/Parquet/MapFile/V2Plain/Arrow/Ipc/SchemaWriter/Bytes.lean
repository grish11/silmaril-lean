module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
open Arrow.RecursiveSchema.Writer.Wire (nameFragment)
open Arrow.MetadataWriter.Wire (words)

public theorem fixed_size : fixed.len = 312 := by decide +kernel
public theorem fixed_ok : fixed.wf = true := by decide +kernel
public theorem len (a b : KBytes) : (a ++ b).len = a.len + b.len := rfl

private def utf (name : String) := Arrow.Writer.emitWords 1 (name.toByteArray.data.toList.map UInt8.toNat)

private theorem utf_len (name : String) : (utf name).len = name.utf8ByteSize := by
  simp [utf, Arrow.Writer.emitWords_length, ← ByteArray.size_data, ← String.size_toByteArray]

private theorem word_len (n : Nat) : (words [n]).len = 4 := by simp [words, Arrow.Writer.emitWords_length]

private theorem spelled (name : String) :
    nameFragment (some name) = words [name.utf8ByteSize] ++ (utf name ++ KBytes.zeros 1) := rfl

public theorem extent (name : String) :
    (metadata name).wf = true ∧ (metadata name).len = size name.utf8ByteSize := by
  unfold metadata
  rw [spelled]
  refine ⟨KBytes.wf_append fixed_ok (KBytes.wf_append (KBytes.wf_append (Arrow.Writer.emitWords_wf _ _)
    (KBytes.wf_append (Arrow.Writer.emitWords_wf _ _) rfl)) rfl), ?_⟩
  simp only [len, fixed_size, word_len, utf_len, size, show ∀ n, (KBytes.zeros n).len = n from fun _ => rfl]
  omega

/-- Transport bounded reads from a fragment to a carrier with the same octets. -/
public structure Piece (s : KBytes) (base : Nat) (p : KBytes) : Prop where
  source : s.wf = true
  wf : p.wf = true
  inside : base + p.len ≤ s.len
  bytes : ∃ rest, s.toList.drop base = p.toList ++ rest

variable {s a b : KBytes} {base off w : Nat}

private theorem left (piece : Piece s base (a ++ b)) (ha : a.wf = true) : Piece s base a := by
  obtain ⟨rest, eq⟩ := piece.bytes
  have bound := piece.inside
  rw [len] at bound
  exact ⟨piece.source, ha, by omega, b.toList ++ rest, by rw [eq, KBytes.toList_append, List.append_assoc]⟩

private theorem right (piece : Piece s base (a ++ b)) (ha : a.wf = true) (hb : b.wf = true) :
    Piece s (base + a.len) b := by
  obtain ⟨rest, eq⟩ := piece.bytes
  have bound := piece.inside
  rw [len] at bound
  refine ⟨piece.source, hb, by omega, rest, ?_⟩
  rw [← List.drop_drop, eq, KBytes.toList_append, List.append_assoc, ← KBytes.length_toList _ ha]
  simp

private theorem window (p : Piece s base a) (within : off + w ≤ a.len) :
    (s.toList.drop (base + off)).take w = (a.toList.drop off).take w := by
  obtain ⟨rest, eq⟩ := p.bytes
  have h := KBytes.length_toList _ p.wf
  rw [← List.drop_drop, eq, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

public theorem octets (p : Piece s base a) (within : off + w ≤ a.len) :
    (s.slice (base + off) w).toByteArray = (a.slice off w).toByteArray := by
  have h := p.inside
  simp only [KBytes.toByteArray, KBytes.toList_slice s _ _ p.source (by omega : base + off + w ≤ s.len),
    KBytes.toList_slice a _ _ p.wf within, window p within]

public theorem word (p : Piece s base a) (within : off + w ≤ a.len) :
    s.readLE (base + off) w = a.readLE off w := by
  have h := p.inside
  rw [KBytes.readLE_eq s p.source, KBytes.readLE_eq a p.wf, KBytes.length_toList s p.source,
    KBytes.length_toList a p.wf, ite_eq_left (by omega), ite_eq_left within, window p within]

public theorem fixedPart {name : String} (p : Piece s 0 (metadata name)) : Piece s 0 fixed :=
  left p fixed_ok

private theorem namePart {name : String} (p : Piece s 0 (metadata name)) :
    Piece s 312 (nameFragment (some name)) := by
  have hw : (nameFragment (some name)).wf = true :=
    KBytes.wf_append (Arrow.Writer.emitWords_wf _ _) (KBytes.wf_append (Arrow.Writer.emitWords_wf _ _) rfl)
  unfold metadata at p
  have rest := right p fixed_ok (KBytes.wf_append hw rfl)
  rw [fixed_size] at rest
  exact left rest hw

public theorem nameBytes {name : String} (p : Piece s 0 (metadata name)) (bound : name.utf8ByteSize < 2^31) :
    s.readLE 312 4 = some name.utf8ByteSize ∧ 316 + name.utf8ByteSize < s.len ∧
      s.readLE (316 + name.utf8ByteSize) 1 = some 0 ∧
      (s.slice 316 name.utf8ByteSize).toByteArray = name.toByteArray := by
  have part := namePart p
  rw [spelled] at part
  have hw : (words [name.utf8ByteSize]).wf = true := Arrow.Writer.emitWords_wf _ _
  have hu : (utf name).wf = true := Arrow.Writer.emitWords_wf _ _
  have wrd := left part hw
  have rest := right part hw (KBytes.wf_append hu rfl)
  rw [word_len] at rest
  have str := left rest hu
  have nul := right rest hu rfl
  rw [utf_len] at nul
  have within := nul.inside
  change 316 + name.utf8ByteSize + 1 ≤ s.len at within
  refine ⟨?_, by omega, ?_, ?_⟩
  · have h := word wrd (off := 0) (w := 4) (by rw [word_len])
    have raw := Arrow.Writer.readLE_emitWords 4 [name.utf8ByteSize] 0 (by simp)
    have narrow : name.utf8ByteSize < 256^4 := by omega
    simpa [words, Nat.mod_eq_of_lt narrow] using h.trans raw
  · exact (word nul (off := 0) (w := 1) (by rfl)).trans rfl
  · apply ByteArray.ext
    apply Array.ext'
    change (s.slice 316 name.utf8ByteSize).toList = name.toByteArray.data.toList
    rw [KBytes.toList_slice s _ _ p.source (by omega)]
    have h := window str (off := 0) (w := name.utf8ByteSize) (by simp [utf_len])
    rw [List.drop_zero, List.take_of_length_le (show (utf name).toList.length ≤ name.utf8ByteSize by
      rw [KBytes.length_toList _ hu, utf_len])] at h
    exact h.trans (Arrow.Writer.emitBytes_bytes _)

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
