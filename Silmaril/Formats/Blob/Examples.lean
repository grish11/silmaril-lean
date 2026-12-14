module

import Silmaril.Formats.Blob.Thms
import Silmaril.Formats.JsonLines.Thms
import Silmaril.Formats.Cbor.WellFormed.Thms

/-! # Whole documents and abstract, partial and relational carriers -/

namespace Silmaril.Blob
open Formats

private def zeroJSON : JSONAst := .scalar (some (.number ⟨false, 0, 0⟩))

example : IsImage zeroJSON (ofOctets [48, 32]) := rfcJSON_alternatives.2.1
example : IsImage (Cbor.Value.uint 0) (ofOctets [24, 0]) := cbor_alternatives.2.1

example (a : JSONAst) : IsRFCJSON (printedJSON.pack a) a := printedJSON_valid a
example (b : Blob) (a : JSONAst) : IsRFCJSON b a ↔ rfcJSON a b := IsFormat.iff_canon

-- A second value, a trailing comma and invalid UTF-8 reject every tree.
example (a : JSONAst) : ¬ IsRFCJSON (ofOctets [48, 32, 49]) a := by
  intro h
  have := (rfcJSON_ofOctets a _).mp (IsFormat.iff_canon.mp h)
  contradiction

example : ¬ ∃ a, rfcJSON a (ofOctets [91, 48, 44, 93]) := by
  rw [exists_rfcJSON_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ a, rfcJSON a (ofOctets [34, 255, 34]) := by
  rw [exists_rfcJSON_iff, octets_ofOctets]; decide +kernel

-- CRLF, no final LF, and an escaped newline in the second string.
example : IsRFCJSONL (ofOctets [48, 13, 10, 34, 92, 110, 34])
    [zeroJSON, .scalar (some (.string [10]))] := by
  apply IsFormat.iff_canon.mpr
  change rfcJSONL _ (ofOctets _)
  unfold rfcJSONL; rw [octets_ofOctets]
  exact ⟨[[48, 13], [34, 92, 110, 34]], Or.inr rfl, by decide, rfl⟩

example : IsImage (⟨[zeroJSON]⟩ : JSONLines) (ofOctets [48, 10]) := by
  change rfcJSONL _ _
  unfold rfcJSONL; rw [octets_ofOctets]
  exact ⟨[[48]], Or.inl rfl, by decide, rfl⟩

example : rfcJSONL [] (ofOctets []) := by
  unfold rfcJSONL; rw [octets_ofOctets]; exact ⟨[], Or.inl rfl, by simp, rfl⟩

example : ¬ ∃ as, rfcJSONL as (ofOctets [48, 10, 10]) := by
  rw [exists_rfcJSONL_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ as, rfcJSONL as (ofOctets [48, 10, 32]) := by
  rw [exists_rfcJSONL_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ as, rfcJSONL as (ofOctets [34, 10, 34]) := by
  rw [exists_rfcJSONL_iff, octets_ofOctets]; decide +kernel

-- An indefinite map, array and chunked byte string, with an extended head.
example : IsCBOR (ofOctets [0xBF, 0x18, 0, 0x9F, 0x5F, 0x41, 1, 0x41, 2, 0xFF, 0xFF, 0xFF])
    (Cbor.Value.map [(.uint 0, .array [.bytes [1, 2]])]) := by
  apply IsFormat.iff_canon.mpr
  change cbor _ (ofOctets _)
  rw [cbor, octets_ofOctets]
  exact ⟨by decide +kernel, rfl⟩

-- CBOR keeps duplicate keys and raw text. DRISL rejects both examples below.
example : cbor (.map [(.text [], .uint 0), (.text [], .uint 1)])
    (ofOctets [0xA2, 0x60, 0, 0x60, 1]) := by
  rw [cbor, octets_ofOctets]; exact ⟨by decide +kernel, rfl⟩

example : cbor (.text [255]) (ofOctets [0x61, 255]) := by
  rw [cbor, octets_ofOctets]; exact ⟨by decide +kernel, rfl⟩

example : ¬ ∃ a, cbor a (ofOctets [0, 0]) := by
  rw [exists_cbor_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ a, cbor a (ofOctets [0xBF, 0, 0xFF]) := by
  rw [exists_cbor_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ a, drisl a (ofOctets [24, 0]) := by
  rw [drisl, exists_profiled_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ a, drisl a (ofOctets [0xA2, 0x60, 0, 0x60, 1]) := by
  rw [drisl, exists_profiled_iff, octets_ofOctets]; decide +kernel

example : ¬ ∃ a, drisl a (ofOctets [0x61, 255]) := by
  rw [drisl, exists_profiled_iff, octets_ofOctets]; decide +kernel

example : (∃! b, drisl (.float 8 0) b) ∧ ¬ (∃ b, atProtoDRISL (.float 8 0) b) :=
  ⟨profiled_existsUnique_iff.mpr rfl, fun ⟨_, h⟩ => Bool.noConfusion (profiled_iff.mp h).1⟩

example : BlobLike? DRISL := inferInstance
example : toBlob? (⟨.uint (2 ^ 63)⟩ : ATProtoDRISL) = none := rfl

example : IsATProtoDRISL (ofOctets [0]) (Cbor.Value.uint 0) :=
  IsFormat.iff_canon.mpr (profiled_iff.mpr ⟨rfl, rfl⟩)

example {b : Blob} {a : CBORAst} [h : IsATProtoDRISL b a] : IsCBOR b a := h.isDRISL.isCBOR

variable {S V : Type} [Image S] [Silmaril.Image CBORAst V] {s t : S} {v : V}

example (h : IsDRISL s v) : ∃ b a, IsImage s b ∧ Silmaril.IsImage v a ∧ drisl a b :=
  h.witness

example [BlobLike S] [Silmaril.IsAtom CBORAst v] (h : IsDRISL s v) (k : IsDRISL t v) :
    ImageEq s t := h.imageEq k

example [BlobLike S] [Silmaril.IsAtom CBORAst v] (h : IsATProtoDRISL s v)
    (k : IsATProtoDRISL t v) (inj : Function.Injective (toBlob (S := S))) : s = t :=
  h.eq_of_injective k inj

-- Relational byte source. Only the short encoding witnesses DRISL.
example : IsDRISL (Cbor.Value.uint 0) (Cbor.Value.uint 0) :=
  IsFormat.of_images cbor_alternatives.1 rfl (profiled_iff.mpr ⟨rfl, rfl⟩)

example (a : CBORAst) : ¬ IsCBOR (Silmaril.Image.Optional.mk (none : Option Blob)) a :=
  fun h => let ⟨_, _, no, _⟩ := h.witness; no

-- A single state with two AST images allows two different canonical byte strings.
private structure Choice where
private instance : Silmaril.Image CBORAst Choice :=
  ⟨fun _ a => a = .uint 0 ∨ a = .uint 1⟩

example : IsDRISL (ofOctets [0]) Choice.mk ∧ IsDRISL (ofOctets [1]) Choice.mk ∧
    ofOctets [0] ≠ ofOctets [1] := by
  refine ⟨IsFormat.of_images rfl (Or.inl rfl) (profiled_iff.mpr ⟨rfl, rfl⟩),
    IsFormat.of_images rfl (Or.inr rfl) (profiled_iff.mpr ⟨rfl, rfl⟩), ?_⟩
  intro e; simpa using congrArg octets e

end Silmaril.Blob
