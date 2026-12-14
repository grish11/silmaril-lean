module

public import Silmaril.Formats.Sqlite.File.Header.Blob.Defs
import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
import Silmaril.Prelude.Header.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.File.Header.Blob

open Silmaril.Formats.Sqlite.File
open Silmaril.Formats.Sqlite.File.Header (Raw)
open Silmaril.Formats.Sqlite.File.Header.Raw (Validated)

theorem validated_ext {h k : Validated} (e : h.raw = k.raw) : h = k := by
  rcases h with ⟨r, a, ha⟩
  rcases k with ⟨s, b, hb⟩
  cases e
  cases Option.some.inj (ha.symm.trans hb)
  rfl

theorem validate?_iff (r : Raw) (h : Validated) :
    r.validate? = some h ↔ r = h.raw := by
  unfold Raw.validate?
  split
  · rename_i e
    exact ⟨by simp, fun eq => by rw [eq, h.accepted] at e; cases e⟩
  · exact ⟨fun e => congrArg Validated.raw (Option.some.inj e),
      fun eq => congrArg some (validated_ext eq)⟩

theorem decode?_iff (b : ByteArray) (h : Validated) :
    Validated.decode? b = some h ↔ b = h.raw.encode := by
  simp [Validated.decode?, Option.bind_eq_some_iff, validate?_iff, Raw.decode?_iff]

theorem fits {b : ByteArray} {r : Raw} (e : b.extract 0 100 = r.encode) :
    100 ≤ b.size := by
  have eq := congrArg ByteArray.size e
  have hs : r.encode.size = 100 := r.size
  rw [ByteArray.size_extract, hs] at eq
  omega

theorem extract_iff_read? (b : ByteArray) (r : Raw) :
    b.extract 0 100 = r.encode ↔ Raw.read? (View.ofByteArray b) = some r := by
  rw [Raw.read?_iff]
  change _ ↔ 100 ≤ b.size ∧ ∀ i, i < 100 → (View.ofByteArray b).get? i = r.encode[i]?
  by_cases hb : 100 ≤ b.size
  · have hr : r.encode.size = 100 := r.size
    have eq := ByteArray.extract_eq_extract_iff_getElem (i := 0) (j := 0) (len := 100)
      (as := b) (bs := r.encode) hb (Nat.le_of_eq hr.symm)
    have self : r.encode.extract 0 100 = r.encode := hr ▸ ByteArray.extract_zero_size
    simp only [Nat.zero_add, self] at eq
    rw [eq, and_iff_right hb]
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    have hbi : i < b.size := Nat.lt_of_lt_of_le hi hb
    have hri : i < r.encode.size := hr.symm ▸ hi
    simp [View.ofByteArray, View.ofBytes, View.get?, Silmaril.Formats.Bytes.length, hbi, hri]
  · exact ⟨fun e => (hb (fits e)).elim, fun e => (hb e.1).elim⟩

theorem append_iff_extract (b : Silmaril.Blob) (r : Raw) :
    (∃ t, Blob.append (Blob.toBlob r) t = b) ↔ b.out.extract 0 100 = r.encode := by
  have hs : r.encode.size = 100 := r.size
  change (∃ t, Blob.append (Blob.ofBytes r.encode) t = b) ↔ _
  constructor
  · rintro ⟨t, rfl⟩
    simpa [Blob.append] using
      ByteArray.extract_append_eq_left (b := t.out) hs.symm
  · intro e
    refine ⟨Blob.ofBytes (b.out.extract 100 b.out.size), ?_⟩
    rw [Blob.append_ofBytes, ← e, ← ByteArray.extract_eq_extract_append_extract 100
      (Nat.zero_le _) (fits e), ByteArray.extract_zero_size]
    simp

theorem map_header (b : ByteArray) :
    (Blob.SQLiteHeader.read? b).map Validated.header = parseHeader? ⟨b⟩ := by
  change ((Raw.decode? (b.extract 0 100)).bind Raw.validate?).map _ = _
  cases hd : Raw.decode? (b.extract 0 100) with
  | none =>
    have hs : b.size < 100 := by
      have := Raw.decode?_isSome (b.extract 0 100)
      simp [hd, ByteArray.size_extract] at this
      omega
    have short : View.extent (View.ofBytes ⟨b⟩) < 100 := hs
    simp only [Option.bind_none, Option.map_none, parseHeader?, Header.read?, short, ↓reduceIte]
  | some r =>
    have seen := (extract_iff_read? b r).1 ((Raw.decode?_iff _ r).1 hd)
    rw [← Raw.project?_of_read? ⟨b⟩ r seen, Option.bind_some, Raw.validate?]
    split <;> simp_all

private theorem segment_iff_extract (b : ByteArray) (r : Raw) :
    Blob.segment? ⟨0, 100⟩ b = some r.encode ↔ b.extract 0 100 = r.encode := by
  by_cases hb : 100 ≤ b.size
  · simp [Blob.segment?, Span.Fits, Span.stop, hb]
  · simp [Blob.segment?, Span.Fits, Span.stop, hb, show b.extract 0 100 ≠ r.encode from
      fun e => hb (fits e)]

theorem at_iff_extract (b : Silmaril.Blob) (r : Raw) :
    ReadAt (Blob.segment ⟨0, 100⟩) b r ↔ b.out.extract 0 100 = r.encode := by
  rw [readAt_iff (Blob.Bytes.spec r), Blob.segment_at]
  simpa [show Blob.bytes r = r.encode from rfl] using segment_iff_extract b.out r

universe u v

theorem iff_witness {S : Type u} [Blob.Image S] {H : Type v} [Silmaril.Image Raw H]
    (s : S) (h : H) :
    Blob.SQLiteHeader s h ↔
      ∃ r : Raw, IsImage h r ∧ ∃ t, Blob.IsImage s (Blob.append (Blob.toBlob r) t) := by
  have tail (b : Silmaril.Blob) (r : Raw) :=
    (at_iff_extract b r).trans (append_iff_extract b r).symm
  constructor
  · rintro ⟨r, hr, b, hb, seen⟩
    obtain ⟨t, rfl⟩ := (tail b r).1 seen
    exact ⟨r, hr, t, hb⟩
  · rintro ⟨r, hr, t, ht⟩
    exact ⟨r, hr, _, ht, (tail _ r).2 ⟨t, rfl⟩⟩

theorem iff_overlap {S : Type u} [Silmaril.Image Raw S] [Blob.Image S] [Blob.SQLiteHeaders S]
    {H : Type v} [Silmaril.Image Raw H] (s : S) (h : H) :
    Blob.SQLiteHeader s h ↔ ∃ r : Raw, IsImage s r ∧ IsImage h r := by
  have exactPrefix (r t : Raw) : ReadAt (Blob.segment ⟨0, 100⟩) (Blob.toBlob r) t ↔ r = t := by
    rw [at_iff_extract]
    have contents : (Blob.toBlob r).out = r.encode := by
      change (Blob.ofBytes r.encode).out = _
      simp
    have self : r.encode.extract 0 100 = r.encode := r.size ▸ ByteArray.extract_zero_size
    rw [contents, self, ← Raw.decode?_iff, Raw.decode?_encode, Option.some.injEq]
  constructor
  · rintro ⟨t, ht, b, hb, seen⟩
    obtain ⟨r, hr, rfl⟩ := (Silmaril.Header.Images.blob_iff (R := Raw) s b).1 hb
    exact ⟨t, (exactPrefix r t).1 seen ▸ hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨r, ht, _, (Silmaril.Header.Images.mem_iff s r).1 hr, (exactPrefix r r).2 rfl⟩

end Silmaril.Proofs.Formats.Sqlite.File.Header.Blob
