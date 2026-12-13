module

public import Silmaril.Formats.Sqlite.File.Header.Blob.Defs
public import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
public import Silmaril.Prelude.Blob.Facts.Defs
import Silmaril.Prelude.Image.Facts.Thms
import Silmaril.Proofs.Formats.Sqlite.File.Header.Blob.Prefix

/-! # Exact header images and accepted database header prefixes -/

public section

namespace Silmaril.Formats.Sqlite.File.Header.Raw

theorem canonImage (r : Raw) : Blob.CanonImage r (Blob.ofBytes r.encode) :=
  Blob.Bytes.spec r

theorem isImage_iff_decode? (r : Raw) (b : ByteArray) :
    Blob.IsImage r (Blob.ofBytes b) ↔ decode? b = some r :=
  Erased.mk_inj.trans (decode?_iff b r).symm

@[simp] theorem toBlob_inj {r s : Raw} : Blob.toBlob r = Blob.toBlob s ↔ r = s :=
  ⟨fun e => Option.some.inj ((decode?_encode r).symm.trans
    ((decode?_iff _ s).2 (Erased.mk_inj.mp e))), congrArg Blob.toBlob⟩

theorem extract_iff_read? (b : ByteArray) (r : Raw) :
    b.extract 0 100 = r.encode ↔ Raw.read? (View.ofByteArray b) = some r :=
  Proofs.Formats.Sqlite.File.Header.Blob.extract_iff_read? b r

theorem validate?_iff (r : Raw) (h : Validated) :
    r.validate? = some h ↔ r = h.raw :=
  Proofs.Formats.Sqlite.File.Header.Blob.validate?_iff r h

namespace Validated

@[ext] theorem ext {h k : Validated} (e : h.raw = k.raw) : h = k :=
  Proofs.Formats.Sqlite.File.Header.Blob.validated_ext e

instance : DecidableEq Validated := fun h k =>
  decidable_of_iff (h.raw = k.raw) ⟨ext, congrArg Validated.raw⟩

theorem decode?_iff (b : ByteArray) (h : Validated) :
    decode? b = some h ↔ b = h.raw.encode :=
  Proofs.Formats.Sqlite.File.Header.Blob.decode?_iff b h

@[simp] theorem decode?_encode (h : Validated) :
    decode? h.raw.encode = some h := (decode?_iff _ _).2 rfl

theorem canonImage (h : Validated) : Blob.CanonImage h (Blob.ofBytes h.raw.encode) :=
  Blob.Bytes.spec h

theorem isImage_iff_decode? (h : Validated) (b : ByteArray) :
    Blob.IsImage h (Blob.ofBytes b) ↔ decode? b = some h :=
  Erased.mk_inj.trans (decode?_iff b h).symm

@[simp] theorem toBlob_inj {h k : Validated} : Blob.toBlob h = Blob.toBlob k ↔ h = k :=
  ⟨fun e => ext (Raw.toBlob_inj.mp e), congrArg Blob.toBlob⟩

end Validated
end Silmaril.Formats.Sqlite.File.Header.Raw

namespace Silmaril.Blob.SQLiteHeader

open Formats.Sqlite.File (View parseHeader?)
open Formats.Sqlite.File.Header (Raw)
open Formats.Sqlite.File.Header.Raw (Validated)

universe u v
variable {S : Type u} [Image S] {s : S} {b : Blob} {h k : Validated}

/-- A successful existential read, even for a relational source. -/
theorem iff_read (s : S) (h : Validated) :
    SQLiteHeader s h ↔ Read (segment ⟨0, 100⟩) s h :=
  Proofs.Formats.Sqlite.File.Header.Blob.read_iff s h

theorem iff_append (hb : CanonImage s b) :
    SQLiteHeader s h ↔ ∃ t, append (toBlob h) t = b :=
  ⟨fun ⟨t, ht⟩ => ⟨t, hb.only ht⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm ▸ hb.mem⟩⟩

/-- Lift recognition on any representative of a possibly multivalued source. -/
theorem of_image {T : Type v} [Image T] [BlobLike T] {t : T}
    (ht : SQLiteHeader t h) (hs : IsImage s (toBlob t)) : SQLiteHeader s h :=
  let ⟨tail, e⟩ := (iff_append (Silmaril.Canon.image t)).1 ht
  ⟨tail, e.symm ▸ hs⟩

theorem iff_isPrefix [BlobLike S] (s : S) (h : Validated) :
    SQLiteHeader s h ↔ IsPrefix h s := by
  rw [IsPrefix, Silmaril.Image.satisfies_iff_canon, Silmaril.Image.satisfies_iff_canon]
  exact iff_append (Silmaril.Canon.image s)

theorem iff_extract (hb : CanonImage s b) :
    SQLiteHeader s h ↔ b.out.extract 0 100 = h.raw.encode :=
  (iff_append hb).trans (Proofs.Formats.Sqlite.File.Header.Blob.append_iff_extract b h.raw)

theorem iff_read?_of_canonImage (hb : CanonImage s b) :
    SQLiteHeader s h ↔ read? b.out = some h :=
  (iff_extract hb).trans (Validated.decode?_iff _ _).symm

theorem iff_bytes [Bytes S] (s : S) (h : Validated) :
    SQLiteHeader s h ↔ (bytes s).extract 0 100 = h.raw.encode := by
  simpa only [ofBytes, Erased.out_mk] using iff_extract (h := h) (Bytes.spec s)

instance [Bytes S] (s : S) (h : Validated) : Decidable (SQLiteHeader s h) :=
  decidable_of_iff _ (iff_bytes s h).symm

theorem iff_raw_read? [Bytes S] (s : S) (h : Validated) :
    SQLiteHeader s h ↔ Raw.read? (View.ofByteArray (bytes s)) = some h.raw :=
  (iff_bytes s h).trans (Raw.extract_iff_read? _ _)

/-- Every field, including the opaque expansion space, retains its big-endian wire value. -/
theorem readBE? [Bytes S] (hh : SQLiteHeader s h) (f : Raw.Field) :
    View.readBE? (View.ofByteArray (bytes s)) f.offset f.width = some (h.raw.value f) :=
  ((Raw.read?_iff _ _).1 ((iff_raw_read? s h).1 hh)).readBE? f

theorem iff_read? [Bytes S] (s : S) (h : Validated) :
    SQLiteHeader s h ↔ read? s = some h :=
  (iff_bytes s h).trans (Validated.decode?_iff _ _).symm

/-- The projection agrees even on short or malformed input. -/
theorem map_header [Bytes S] (s : S) :
    (read? s).map Validated.header = parseHeader? ⟨bytes s⟩ :=
  Proofs.Formats.Sqlite.File.Header.Blob.map_header (bytes s)

theorem parseHeader?_iff [Bytes S] (s : S) (a : Formats.Sqlite.File.Header) :
    parseHeader? ⟨bytes s⟩ = some a ↔ ∃ h, SQLiteHeader s h ∧ h.header = a := by
  rw [← map_header, Option.map_eq_some_iff]
  simp only [iff_read?]

theorem of_append (h : Validated) (t : Blob) : SQLiteHeader (append (toBlob h) t) h :=
  ⟨t, rfl⟩

theorem of_append_bytes (h : Validated) (t : ByteArray) : SQLiteHeader (h.raw.encode ++ t) h :=
  (iff_bytes _ h).2 (ByteArray.extract_append_eq_left h.raw.size.symm)

instance self (h : Validated) : SQLiteHeader h h :=
  (iff_bytes h h).2 (h.raw.size ▸ ByteArray.extract_zero_size)

theorem not_of_short (hb : CanonImage s b) (short : length b < 100) : ¬ SQLiteHeader s h :=
  fun hh => Nat.not_le_of_gt short (Proofs.Formats.Sqlite.File.Header.Blob.fits
    ((iff_extract hb).1 hh))

theorem not_of_mismatch (hb : CanonImage s b) (wrong : b.out.extract 0 100 ≠ h.raw.encode) :
    ¬ SQLiteHeader s h := fun seen => wrong ((iff_extract hb).1 seen)

/-- At most one source image suffices. No evaluator or whole-file validity is required. -/
theorem unique [atom : IsAtom s] (hh : SQLiteHeader s h) (hk : SQLiteHeader s k) : h = k := by
  obtain ⟨_, ht⟩ := hh.witness
  have hb := atom.canonImage ht
  exact Option.some.inj (((iff_read?_of_canonImage hb).1 hh).symm.trans
    ((iff_read?_of_canonImage hb).1 hk))

/-- Open this scope to use `canon? Validated s` for concrete byte providers. -/
scoped instance partialCanon [Bytes S] : PartialCanon Validated S :=
  ⟨read?, iff_read?⟩

theorem canonImage [IsAtom s] (hh : SQLiteHeader s h) : Silmaril.CanonImage s h :=
  ⟨hh, fun hk => unique hk hh⟩

end Silmaril.Blob.SQLiteHeader
