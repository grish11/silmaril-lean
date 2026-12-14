module

public import Silmaril.Formats.Blob.Defs
public import Silmaril.Formats.Blob.Relation.Thms
public import Silmaril.Formats.Cbor.Interpret.Thms
public import Silmaril.Formats.Cbor.Drisl.Thms
public import Silmaril.Formats.JsonWire.Encoding.Thms
import Silmaril.Formats.JsonWire.Thms
import Silmaril.Formats.Cbor.WellFormed.Thms
import Silmaril.Proofs.Formats.Blob.Lines
import Silmaril.Proofs.Formats.Blob.Profile

/-! # Language equivalences, ordinary alternatives and deterministic profiles -/

@[expose] public section

namespace Silmaril.Blob

open Formats

@[simp] theorem octets_ofOctets (w : List UInt8) : octets (ofOctets w) = w := by
  simp only [octets, ofOctets, ofBytes, Erased.out_mk]
  exact Formats.Bytes.toList_ofList w

@[simp] theorem ofOctets_octets (b : Blob) : ofOctets (octets b) = b := by
  simp [octets, ofOctets, ofBytes]

theorem octets_eq_iff {b : Blob} {w : List UInt8} : octets b = w ↔ b = ofOctets w :=
  ⟨fun e => (ofOctets_octets b).symm.trans (congrArg ofOctets e), fun e => e ▸ octets_ofOctets w⟩

/-! ## Exact grammar coverage -/

@[simp] theorem rfcJSON_ofOctets (a : JSONAst) (w : List UInt8) :
    rfcJSON a (ofOctets w) ↔ JsonWire.parse? (Formats.Bytes.ofList w) = some a := by
  simp [rfcJSON, ofOctets, ofBytes]

theorem exists_rfcJSON_iff (b : Blob) :
    (∃ a, rfcJSON a b) ↔ octets b ∈ JsonBytes.language .rfc8259 :=
  Option.isSome_iff_exists.symm.trans (JsonWire.parse?_isSome_iff_isJson ⟨b.out⟩)

theorem exists_rfcJSONL_iff (b : Blob) :
    (∃ as, rfcJSONL as b) ↔ octets b ∈ Formats.JsonLines.language .jsonLines .rfc8259 :=
  Proofs.Formats.Blob.lines_iff b

theorem exists_cbor_iff (b : Blob) : (∃ a, cbor a b) ↔ octets b ∈ Cbor.wellFormed :=
  Cbor.exists_hasValue_iff _

instance : Format.Unambiguous rfcJSON := ⟨fun h k => Option.some.inj (h.symm.trans k)⟩
instance : Format.Unambiguous rfcJSONL := ⟨Proofs.Formats.Blob.lines_unique⟩
instance : Format.Unambiguous cbor := ⟨fun h k => Cbor.HasValue.unique h k⟩

/-! ## Selected encodings and genuine alternatives -/

instance : Decoder printedJSON where
  decode? b := JsonWire.parse? ⟨b⟩
  roundtrip := JsonWire.parse_encode

theorem printedJSON_valid (a : JSONAst) : IsRFCJSON (printedJSON.pack a) a :=
  IsFormat.iff_canon.mpr (by
    change JsonWire.parse? ⟨(ofBytes (JsonWire.encode a).data).out⟩ = some a
    simpa [ofBytes] using JsonWire.parse_encode a)

instance (a : JSONAst) : HasImage a :=
  ⟨_, IsFormat.iff_canon.mp (printedJSON_valid a)⟩

theorem cbor_encode {a : CBORAst} (h : a.Encodable) : cbor a (ofOctets a.encode) := by
  simpa [cbor] using Cbor.hasValue_encode a h

/-- The same ordered decimal zero, with and without trailing whitespace. -/
theorem rfcJSON_alternatives :
    let zero : JSONAst := .scalar (some (.number ⟨false, 0, 0⟩))
    rfcJSON zero (ofOctets [0x30]) ∧ rfcJSON zero (ofOctets [0x30, 0x20]) ∧
      ofOctets [0x30] ≠ ofOctets [0x30, 0x20] := by
  refine ⟨(rfcJSON_ofOctets _ _).mpr rfl, (rfcJSON_ofOctets _ _).mpr rfl, ?_⟩
  intro h; simpa using congrArg octets h

/-- The same unsigned zero, with a short or an extended argument. -/
theorem cbor_alternatives :
    cbor (.uint 0) (ofOctets [0]) ∧ cbor (.uint 0) (ofOctets [0x18, 0]) ∧
      ofOctets [0] ≠ ofOctets [0x18, 0] := by
  simp only [cbor, octets_ofOctets]
  refine ⟨⟨by decide +kernel, rfl⟩, ⟨by decide +kernel, rfl⟩, ?_⟩
  intro h; simpa using congrArg octets h

/-! ## Profile validity and canonicity -/

variable {p : Cbor.Drisl.Profile} {a : CBORAst} {b : Blob}

/-- An equivalence for the whole language, including the input bytes. -/
theorem profiled_iff :
    profiled p a b ↔ Cbor.Drisl.ok p a = true ∧ b = ofOctets a.encode :=
  (Proofs.Formats.Blob.profile_iff p (octets b) a).trans (and_congr_right fun _ => octets_eq_iff)

instance : Format.Unambiguous (profiled p) := ⟨fun h k => Cbor.HasValue.unique h.1 k.1⟩

instance : Format.Deterministic (profiled p) :=
  ⟨fun h k => (profiled_iff.mp h).2.trans (profiled_iff.mp k).2.symm⟩

theorem exists_profiled_iff (p : Cbor.Drisl.Profile) (b : Blob) :
    (∃ a, profiled p a b) ↔ octets b ∈ Cbor.Drisl.language p :=
  ⟨fun ⟨_, h⟩ => h.2, fun h =>
    let ⟨v, hv⟩ := (exists_cbor_iff b).mpr (Cbor.Drisl.language_le_wellFormed p h)
    ⟨v, hv, h⟩⟩

theorem profiled_existsUnique_iff :
    (∃! b, profiled p a b) ↔ Cbor.Drisl.ok p a = true :=
  ⟨fun ⟨_, h, _⟩ => (profiled_iff.mp h).1, fun h =>
    ⟨ofOctets a.encode, profiled_iff.mpr ⟨h, rfl⟩, fun _ k => (profiled_iff.mp k).2⟩⟩

/-- Specialize the whole-language bijection to erased sources and plain ASTs. -/
theorem isProfiled_existsUnique_iff (p : Cbor.Drisl.Profile) (a : CBORAst) :
    (∃! b : Blob, IsFormat (profiled p) b a) ↔ Cbor.Drisl.ok p a = true := by
  have h (b : Blob) : IsFormat (profiled p) b a ↔ profiled p a b := IsFormat.iff_canon
  simp only [h, profiled_existsUnique_iff]

theorem isDRISL_existsUnique_iff (a : CBORAst) :
    (∃! b : Blob, IsDRISL b a) ↔ Cbor.Drisl.ok .drislExactCid a = true :=
  isProfiled_existsUnique_iff _ a

theorem isATProtoDRISL_existsUnique_iff (a : CBORAst) :
    (∃! b : Blob, IsATProtoDRISL b a) ↔ Cbor.Drisl.ok .atprotoCoreExactCid a = true :=
  isProfiled_existsUnique_iff _ a

/-- The wrapper has no image for invalid trees. -/
instance : BlobLike? (Format.View (profiled p)) where
  value? x := if Cbor.Drisl.ok p x.ast then some (ofOctets x.ast.encode) else none
  spec x b := by
    change profiled p x.ast b ↔ _
    rw [profiled_iff]
    cases Cbor.Drisl.ok p x.ast <;> simp [eq_comm]

universe u v
variable {S : Type u} {V : Type v} [Image S] [Silmaril.Image CBORAst V] {s : S} {v : V}

/-- Profile membership must be checked on the same byte witness as the CBOR
interpretation. A singleton source lets us factor the check out. -/
theorem isProfiled_iff_check [BlobLike S] :
    IsFormat (profiled p) s v ↔ IsCBOR s v ∧ Cbor.Drisl.check p (octets (toBlob s)) = true := by
  rw [IsCBOR, IsFormat.iff_source (Silmaril.Canon.image s),
    IsFormat.iff_source (Silmaril.Canon.image s), Cbor.Drisl.check_iff]
  simp only [profiled, ← and_assoc, exists_and_right]

theorem IsFormat.isCBOR (h : IsFormat (profiled p) s v) : IsCBOR s v :=
  h.mono fun _ _ e => e.1

theorem IsATProtoDRISL.isDRISL (h : IsATProtoDRISL s v) : IsDRISL s v :=
  h.mono fun _ _ e => ⟨e.1, Cbor.Drisl.drislNoFloats_le_drisl
    (Cbor.Drisl.atprotoCore_le_drislNoFloats e.2)⟩

end Silmaril.Blob
