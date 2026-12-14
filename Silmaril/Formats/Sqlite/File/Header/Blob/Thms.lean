module

public import Silmaril.Formats.Sqlite.File.Header.Blob.Defs
public import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
public import Silmaril.Prelude.Blob.Facts.Defs
public import Silmaril.Prelude.Header.Thms
import Silmaril.Prelude.Image.Facts.Thms
import Silmaril.Proofs.Formats.Sqlite.File.Header.Blob.Prefix

/-! # Exact header images and relational database header prefixes -/

public section

namespace Silmaril.Formats.Sqlite.File.Header.Raw

theorem canonImage (r : Raw) : Blob.CanonImage r (Blob.ofBytes r.encode) :=
  Blob.Bytes.spec r

theorem isImage_iff_decode? (r : Raw) (b : ByteArray) :
    Blob.IsImage r (Blob.ofBytes b) ↔ decode? b = some r := by
  rw [Blob.IsImage, (canonImage r).iff_eq, decode?_iff]
  simp

@[simp] theorem toBlob_inj {r s : Raw} : Blob.toBlob r = Blob.toBlob s ↔ r = s :=
  ⟨Silmaril.Header.Faithful.injective, congrArg Blob.toBlob⟩

theorem extract_iff_read? (b : ByteArray) (r : Raw) :
    b.extract 0 100 = r.encode ↔ Raw.read? (View.ofByteArray b) = some r :=
  Proofs.Formats.Sqlite.File.Header.Blob.extract_iff_read? b r

theorem validate?_iff (r : Raw) (h : Validated) :
    r.validate? = some h ↔ r = h.raw :=
  Proofs.Formats.Sqlite.File.Header.Blob.validate?_iff r h

theorem Validated.valid (h : Validated) : h.raw.Valid := by simp [Valid, h.accepted]

theorem valid_iff (r : Raw) : r.Valid ↔ ∃ h : Validated, h.raw = r :=
  ⟨fun ok => ⟨.ofValid r ok, rfl⟩, fun ⟨h, eq⟩ => eq ▸ h.valid⟩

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
    Blob.IsImage h (Blob.ofBytes b) ↔ decode? b = some h := by
  rw [Blob.IsImage, (canonImage h).iff_eq, decode?_iff]
  simp

@[simp] theorem toBlob_inj {h k : Validated} : Blob.toBlob h = Blob.toBlob k ↔ h = k :=
  ⟨fun e => ext (Raw.toBlob_inj.mp e), congrArg Blob.toBlob⟩

end Validated
end Silmaril.Formats.Sqlite.File.Header.Raw

namespace Silmaril.Blob.SQLiteHeader

open Formats.Sqlite.File (View parseHeader?)
open Formats.Sqlite.File.Header (Raw)
open Formats.Sqlite.File.Header.Raw (Validated)

universe u v w
variable {S : Type u} [Image S] {H : Type v} [Silmaril.Image Raw H]
variable {s : S} {h : H} {r : Raw} {b : Blob}

/-- A target with a specified singleton image names exactly that header. -/
theorem iff_read_of_image (hr : Silmaril.CanonImage h r) :
    SQLiteHeader s h ↔ Read (segment ⟨0, 100⟩) s r :=
  ⟨fun ⟨_, mem, seen⟩ => hr.only mem ▸ seen, fun seen => ⟨r, hr.mem, seen⟩⟩

theorem iff_read [Silmaril.Canon Raw H] (s : S) (h : H) :
    SQLiteHeader s h ↔ Read (segment ⟨0, 100⟩) s (canon Raw h) :=
  iff_read_of_image (Silmaril.Canon.image h)

/-- No uniqueness assumption on either carrier. -/
theorem iff_exists (s : S) (h : H) :
    SQLiteHeader s h ↔ ∃ r : Raw, Silmaril.IsImage h r ∧ SQLiteHeader s r :=
  ⟨fun ⟨r, mem, seen⟩ => ⟨r, mem, (iff_read s r).2 seen⟩,
   fun ⟨r, mem, seen⟩ => ⟨r, mem, (iff_read s r).1 seen⟩⟩

/-- Enlarging the set of candidate headers preserves a match. -/
theorem mono {K : Type w} [Silmaril.Image Raw K] {k : K}
    (incl : ∀ r : Raw, Silmaril.IsImage h r → Silmaril.IsImage k r) :
    SQLiteHeader s h → SQLiteHeader s k :=
  fun ⟨r, hr, seen⟩ => ⟨r, incl r hr, seen⟩

theorem iff_of_canonImage (hr : Silmaril.CanonImage h r) :
    SQLiteHeader s h ↔ SQLiteHeader s r :=
  (iff_read_of_image hr).trans (iff_read s r).symm

theorem iff_canon [Silmaril.Canon Raw H] (s : S) (h : H) :
    SQLiteHeader s h ↔ SQLiteHeader s (canon Raw h) :=
  iff_of_canonImage (Silmaril.Canon.image h)

theorem iff_extract (hb : CanonImage s b) (hr : Silmaril.CanonImage h r) :
    SQLiteHeader s h ↔ b.out.extract 0 100 = r.encode :=
  (iff_read_of_image hr).trans ((Silmaril.read_iff hb).trans
    (Proofs.Formats.Sqlite.File.Header.Blob.at_iff_extract b r))

theorem iff_append (hb : CanonImage s b) (hr : Silmaril.CanonImage h r) :
    SQLiteHeader s h ↔ ∃ t, append (toBlob r) t = b :=
  (iff_extract hb hr).trans (Proofs.Formats.Sqlite.File.Header.Blob.append_iff_extract b r).symm

/-- Even for multivalued carriers the tail may be empty or arbitrary. -/
theorem iff_witness (s : S) (h : H) :
    SQLiteHeader s h ↔ ∃ r : Raw, Silmaril.IsImage h r ∧ ∃ t, IsImage s (append (toBlob r) t) :=
  Proofs.Formats.Sqlite.File.Header.Blob.iff_witness s h

theorem of_image {T : Type w} [Image T] [BlobLike T] {t : T}
    (ht : SQLiteHeader t h) (hs : IsImage s (toBlob t)) : SQLiteHeader s h :=
  let ⟨r, hr, hb⟩ := ht.witness
  ⟨r, hr, toBlob t, hs, (Silmaril.read_iff (Silmaril.Canon.image t)).1 hb⟩

theorem iff_isPrefix [BlobLike S] [Silmaril.Canon Raw H] (s : S) (h : H) :
    SQLiteHeader s h ↔ IsPrefix (canon Raw h) s := by
  rw [IsPrefix, Silmaril.Image.satisfies_iff_canon, Silmaril.Image.satisfies_iff_canon]
  exact iff_append (Silmaril.Canon.image s) (Silmaril.Canon.image h)

theorem iff_readRaw?_of_canonImage (hb : CanonImage s b) (hr : Silmaril.CanonImage h r) :
    SQLiteHeader s h ↔ readRaw? b.out = some r :=
  (iff_extract hb hr).trans (Raw.decode?_iff _ _).symm

theorem iff_bytes [Bytes S] [Silmaril.Canon Raw H] (s : S) (h : H) :
    SQLiteHeader s h ↔ (bytes s).extract 0 100 = (canon Raw h).encode := by
  simpa using iff_extract (Bytes.spec s) (Silmaril.Canon.image h)

instance [Bytes S] [Silmaril.Canon Raw H] (s : S) (h : H) : Decidable (SQLiteHeader s h) :=
  decidable_of_iff _ (iff_bytes s h).symm

theorem iff_readRaw? [Bytes S] [Silmaril.Canon Raw H] (s : S) (h : H) :
    SQLiteHeader s h ↔ readRaw? s = some (canon Raw h) :=
  (iff_bytes s h).trans (Raw.decode?_iff _ _).symm

theorem readRaw?_isSome [Bytes S] (s : S) : (readRaw? s).isSome ↔ 100 ≤ (bytes s).size := by
  rw [readRaw?, Raw.decode?_isSome, ByteArray.size_extract]
  omega

theorem iff_raw_read? [Bytes S] [Silmaril.Canon Raw H] (s : S) (h : H) :
    SQLiteHeader s h ↔ Raw.read? (View.ofByteArray (bytes s)) = some (canon Raw h) :=
  (iff_bytes s h).trans (Raw.extract_iff_read? _ _)

/-- Every wire field retains its unsigned big-endian value. -/
theorem readBE? [Bytes S] [Silmaril.Canon Raw H] (hh : SQLiteHeader s h) (f : Raw.Field) :
    View.readBE? (View.ofByteArray (bytes s)) f.offset f.width = some ((canon Raw h).value f) :=
  ((Raw.read?_iff _ _).1 ((iff_raw_read? s h).1 hh)).readBE? f

theorem of_append [Silmaril.Canon Raw H] (h : H) (t : Blob) :
    SQLiteHeader (append (toBlob (canon Raw h)) t) h :=
  (iff_witness _ _).2 ⟨_, (Silmaril.Canon.image h).mem, t, rfl⟩

theorem of_append_bytes [Silmaril.Canon Raw H] (h : H) (t : ByteArray) :
    SQLiteHeader ((canon Raw h).encode ++ t) h :=
  (iff_bytes _ h).2 (ByteArray.extract_append_eq_left (canon Raw h).size.symm)

instance self_raw (r : Raw) : SQLiteHeader r r :=
  (iff_bytes r r).2 (r.size ▸ ByteArray.extract_zero_size)

theorem not_of_short (hb : CanonImage s b) (short : length b < 100) : ¬ SQLiteHeader s h :=
  fun ⟨r, _, seen⟩ => Nat.not_le_of_gt short (Proofs.Formats.Sqlite.File.Header.Blob.fits
    ((Proofs.Formats.Sqlite.File.Header.Blob.at_iff_extract b r).1 ((Silmaril.read_iff hb).1 seen)))

theorem not_of_mismatch (hb : CanonImage s b) (hr : Silmaril.CanonImage h r)
    (wrong : b.out.extract 0 100 ≠ r.encode) : ¬ SQLiteHeader s h :=
  fun seen => wrong ((iff_extract hb hr).1 seen)

theorem unique_raw [atom : IsAtom s] {t : Raw}
    (hr : SQLiteHeader s r) (ht : SQLiteHeader s t) : r = t := by
  obtain ⟨b, hb, _⟩ := (iff_read s r).1 hr
  have decoded (k : Raw) := iff_readRaw?_of_canonImage (atom.canonImage hb) (Silmaril.Canon.image k)
  exact Option.some.inj (((decoded r).1 hr).symm.trans ((decoded t).1 ht))

/-- Once a prefix is known, matching an arbitrary target is just membership. -/
theorem iff_mem_of_match [IsAtom s] (hr : SQLiteHeader s r) :
    SQLiteHeader s h ↔ Silmaril.IsImage h r :=
  ⟨fun hh => let ⟨_, mem, seen⟩ := (iff_exists s h).1 hh; unique_raw seen hr ▸ mem,
   fun mem => (iff_exists s h).2 ⟨r, mem, hr⟩⟩

/-- A uniquely readable prefix suffices even when the tail has many images. -/
theorem iff_mem_of_readBoth (hr : ReadBoth (segment ⟨0, 100⟩) s r) :
    SQLiteHeader s h ↔ Silmaril.IsImage h r :=
  ⟨fun ⟨t, mem, seen⟩ =>
    Raw.toBlob_inj.mp ((valEq_iff_toBlob_eq r t).1 (hr.1.valEq seen)) ▸ mem,
   fun mem => ⟨r, mem, hr.read⟩⟩

theorem iff_mem [Bytes S] (e : readRaw? s = some r) :
    SQLiteHeader s h ↔ Silmaril.IsImage h r :=
  iff_mem_of_match ((iff_readRaw? s r).2 e)

/-- A field shared by every possible target header is fixed in a matching source. -/
theorem readBE?_of_fixed [Bytes S] (hh : SQLiteHeader s h) (f : Raw.Field) (n : Nat)
    (fixed : ∀ r : Raw, Silmaril.IsImage h r → r.value f = n) :
    View.readBE? (View.ofByteArray (bytes s)) f.offset f.width = some n :=
  let ⟨r, mem, seen⟩ := (iff_exists s h).1 hh
  (seen.readBE? f).trans (congrArg some (fixed r mem))

/-- The raw values agree. The target carriers or their metadata may differ. -/
theorem canon_eq [IsAtom s] [Silmaril.Canon Raw H] {K : Type w} [Silmaril.Image Raw K]
    [Silmaril.Canon Raw K] {k : K} (hh : SQLiteHeader s h) (hk : SQLiteHeader s k) :
    canon Raw h = canon Raw k :=
  unique_raw ((iff_canon s h).1 hh) ((iff_canon s k).1 hk)

/-! ## Validated prefixes -/

theorem iff_read? [Bytes S] (s : S) (h : Validated) :
    SQLiteHeader s h ↔ read? s = some h :=
  (iff_bytes s h).trans (Validated.decode?_iff _ _).symm

theorem map_header [Bytes S] (s : S) :
    (read? s).map Validated.header = parseHeader? ⟨bytes s⟩ :=
  Proofs.Formats.Sqlite.File.Header.Blob.map_header (bytes s)

theorem parseHeader?_iff [Bytes S] (s : S) (a : Formats.Sqlite.File.Header) :
    parseHeader? ⟨bytes s⟩ = some a ↔ ∃ h : Validated, SQLiteHeader s h ∧ h.header = a := by
  rw [← map_header, Option.map_eq_some_iff]
  simp only [iff_read?]

instance self (h : Validated) : SQLiteHeader h h :=
  (iff_bytes h h).2 (h.raw.size ▸ ByteArray.extract_zero_size)

theorem unique [IsAtom s] {h k : Validated} (hh : SQLiteHeader s h) (hk : SQLiteHeader s k) :
    h = k := Validated.ext (canon_eq hh hk)

scoped instance partialCanon [Bytes S] : PartialCanon Validated S :=
  ⟨read?, iff_read?⟩

theorem canonImage [IsAtom s] {h : Validated} (hh : SQLiteHeader s h) : Silmaril.CanonImage s h :=
  ⟨hh, fun hk => unique hk hh⟩

end Silmaril.Blob.SQLiteHeader

namespace Silmaril.Blob

open Formats.Sqlite.File.Header (Raw)

universe u v
variable {H : Type v} [Silmaril.Image Raw H] {S : Type u} [Image S]

/-- If the source is itself a set of whole headers, prefix recognition is overlap. -/
theorem SQLiteHeader.iff_overlap [Silmaril.Image Raw S] [SQLiteHeaders S] (s : S) (h : H) :
    SQLiteHeader s h ↔ ∃ r : Raw, Silmaril.IsImage s r ∧ Silmaril.IsImage h r :=
  Proofs.Formats.Sqlite.File.Header.Blob.iff_overlap s h

variable [Image H]

theorem SQLiteHeaders.blob_iff [SQLiteHeaders H] (h : H) (b : Blob) :
    IsImage h b ↔ ∃ r : Raw, Silmaril.IsImage h r ∧ b = toBlob r :=
  Header.Images.blob_iff h b

/-- A width guarantee without the nonemptiness required by `Blob.Sized`. -/
theorem SQLiteHeaders.length_eq [SQLiteHeaders H] {h : H} {b : Blob} (hb : IsImage h b) :
    length b = 100 :=
  let ⟨r, _, e⟩ := (SQLiteHeaders.blob_iff h b).1 hb
  e.symm ▸ Sized.size_eq (Silmaril.Canon.image r).mem

variable [Silmaril.Canon Raw H] [SpecificSQLiteHeader H]

/-- Supply bytes from the specific header when there is no independent provider. -/
@[instance_reducible] def SpecificSQLiteHeader.provider : Bytes H :=
  ⟨fun h => (SpecificSQLiteHeader.raw h).encode, Header.Specific.blobImage (R := Raw)⟩

theorem SQLiteHeader.iff_specific (s : S) (h : H) :
    SQLiteHeader s h ↔ SQLiteHeader s (SpecificSQLiteHeader.raw h) :=
  SQLiteHeader.iff_canon s h

theorem SQLiteHeader.iff_prefix [BlobLike S] (s : S) (h : H) :
    SQLiteHeader s h ↔ IsPrefix h s := by
  rw [IsPrefix, Silmaril.Image.satisfies_iff (Header.Specific.blobImage (R := Raw) h),
    Silmaril.Image.satisfies_iff_canon]
  exact SQLiteHeader.iff_append (Silmaril.Canon.image s) (Header.Specific.image h)

end Silmaril.Blob
