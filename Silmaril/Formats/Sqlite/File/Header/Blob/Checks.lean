module

import Silmaril.Formats.Sqlite.File.Header.Blob.Window.Thms
import Silmaril.Formats.Sqlite.File.Write.Defs

namespace Silmaril.Formats.Sqlite.File.Header

open Raw (Validated)
open Blob (SQLiteHeader)
open scoped Blob.SQLiteHeader

example : Blob.width Raw = 100 ∧ Blob.width Validated = 100 := ⟨rfl, rfl⟩

example {S : Type} [Blob.Image S] [BlobLike S] (s : S) (h k : Validated)
    [hh : SQLiteHeader s h] [hk : SQLiteHeader s k] : h = k :=
  SQLiteHeader.unique hh hk

example (s : ByteArray) (h : Validated) :
    canon? Validated s = some h ↔ SQLiteHeader s h := (SQLiteHeader.iff_read? s h).symm

-- The existing packed UTF-8 writer's two-page header.
private def sample : Raw := ⟨Bytes.ofList Write.header, by simp [Write.header_length]⟩

private theorem sample_ok : sample.project?.isSome := by decide +kernel

private def packed : Validated := .ofValid sample sample_ok

example (tail : ByteArray) : SQLiteHeader (Write.header.toByteArray ++ tail) packed :=
  SQLiteHeader.of_append_bytes packed tail

example (tail : ByteArray) : CanonImage (Write.header.toByteArray ++ tail) packed :=
  (SQLiteHeader.of_append_bytes packed tail).canonImage

example : Blob.CanonImage packed (Blob.ofBytes Write.header.toByteArray) := packed.canonImage

example : packed.header.pageSize = 512 ∧ packed.header.rawPageCount = 2 := by decide +kernel

-- 00 01 is the 65536 sentinel. The largest root is nonzero, so the
-- incremental-vacuum word may be nonzero too.
private def variant (flag : UInt8) : ByteArray :=
  ⟨#[83,81,76,105,116,101,32,102,111,114,109,97,116,32,51,0,
    0,1,1,1,8,64,32,32,
    1,2,3,4, 0,0,0,3, 0,0,0,0, 0,0,0,0, 0,0,0,1, 0,0,0,4,
    255,255,255,254, 0,0,0,3, 0,0,0,1, 0,0,0,0, 0,0,0,flag, 0,0,0,0,
    0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,2,3,4, 0,46,122,113]⟩

private def first : Validated := (Validated.decode? (variant 1)).get (by decide +kernel)
private def second : Validated := (Validated.decode? (variant 2)).get (by decide +kernel)

example : first.header.pageSize = 65536 ∧ first.header.changeCounter = 0x01020304 ∧
    first.header.cacheSize = -2 ∧ first.header.reserved = 8 ∧
    first.header.incrementalVacuum = true := by decide +kernel

example : first.header = second.header := by decide +kernel

private theorem different : first ≠ second := fun eq =>
  (show first.raw.encode[67]? ≠ second.raw.encode[67]? by decide +kernel)
    (congrArg (fun h : Validated => h.raw.encode[67]?) eq)

example : Blob.toBlob first ≠ Blob.toBlob second := fun e => different (Validated.toBlob_inj.mp e)

example (tail : ByteArray) : ¬ SQLiteHeader (first.raw.encode ++ tail) second :=
  fun seen => different (SQLiteHeader.unique (SQLiteHeader.of_append_bytes first tail) seen)

example : (SQLiteHeader.read? ((variant 1).extract 0 99)).isNone := by decide +kernel
example : (SQLiteHeader.read? ((variant 1).set! 0 0)).isNone := by decide +kernel
example : (SQLiteHeader.read? ((variant 1).set! 21 0)).isNone := by decide +kernel
example : (Raw.decode? ((variant 1).set! 91 7)).isSome ∧
    (SQLiteHeader.read? ((variant 1).set! 91 7)).isNone := by decide +kernel

-- A source with two possible images can witness two distinct headers.
private inductive Source where | either | absent

private instance : Blob.Image Source where
  IsImage s b := s = .either ∧ (b = Blob.toBlob first ∨ b = Blob.toBlob second)

example : SQLiteHeader Source.either first ∧ SQLiteHeader Source.either second :=
  ⟨(SQLiteHeader.self first).of_image ⟨rfl, Or.inl rfl⟩,
   (SQLiteHeader.self second).of_image ⟨rfl, Or.inr rfl⟩⟩

example (h : Validated) : ¬ SQLiteHeader Source.absent h := by
  rintro ⟨_, _, _, ⟨bad, _⟩, _⟩
  cases bad

-- These target sets deliberately have no Blob image.
private inductive Target where | empty | either | onlyFirst

private instance : Silmaril.Image Raw Target where
  IsImage t r := match t with
    | .empty => False
    | .either => r = first.raw ∨ r = second.raw
    | .onlyFirst => r = first.raw

example : SQLiteHeader first.raw Target.either ∧ SQLiteHeader first.raw Target.onlyFirst :=
  ⟨(SQLiteHeader.iff_mem_of_match (SQLiteHeader.self_raw first.raw)).2 (Or.inl rfl),
   (SQLiteHeader.iff_mem_of_match (SQLiteHeader.self_raw first.raw)).2 rfl⟩

example {S : Type} [Blob.Image S] (s : S) : ¬ SQLiteHeader s Target.empty :=
  fun ⟨_, impossible, _⟩ => impossible

-- Expansion space is preserved even when the repository parser rejects it.
private def malformed : Raw := (Raw.decode? ((variant 1).set! 91 7)).get (by decide +kernel)

example : malformed.encode[91]? = some 7 ∧ ¬ malformed.Valid := by decide +kernel
example (tail : ByteArray) : SQLiteHeader (malformed.encode ++ tail) malformed :=
  SQLiteHeader.of_append_bytes malformed tail

example (tail : ByteArray) (h : Validated) : ¬ SQLiteHeader (malformed.encode ++ tail) h :=
  fun hh =>
    let eq : h.raw = malformed := SQLiteHeader.canon_eq hh (SQLiteHeader.of_append_bytes malformed tail)
    (show ¬ malformed.Valid by decide +kernel) (eq ▸ h.valid)

example : Blob.SpecificSQLiteHeader.value first .pageSize = 1 ∧
    Blob.SpecificSQLiteHeader.value first .incrementalVacuum = 1 ∧
    Blob.SpecificSQLiteHeader.value second .incrementalVacuum = 2 := by decide +kernel

example : Blob.SpecificSQLiteHeader.project? first = some first.header := first.accepted

-- Supply exactly the whole-header images for the same sets.
section
local instance : Blob.Image Target :=
  ⟨fun h b => ∃ r : Raw, Silmaril.IsImage h r ∧ Blob.IsImage r b⟩

local instance : Blob.SQLiteHeaders Target := ⟨fun _ _ => Iff.rfl⟩

example : SQLiteHeader Target.either Target.onlyFirst :=
  (SQLiteHeader.iff_overlap _ _).2 ⟨first.raw, Or.inl rfl, rfl⟩

example (b : Blob) : ¬ Blob.IsImage Target.empty b :=
  fun ⟨_, impossible, _⟩ => impossible
end

-- A file longer than the header can match it, but cannot be a whole-header image.
example {H : Type} [Silmaril.Image Raw H] [Blob.Image H] [Blob.SQLiteHeaders H] (h : H) :
    ¬ Blob.IsImage h (Blob.ofBytes (first.raw.encode.push 42)) := by
  intro hb
  have size := Blob.SQLiteHeaders.length_eq hb
  simp [show first.raw.encode.size = 100 from first.raw.size] at size

-- Only the first 100 bytes are observed, irrespective of total extent.
private def sparse (r : Raw) (n : Nat) : Blob.Window :=
  ⟨⟨0, 100 + n⟩, fun i => r.encode[i]?⟩

private theorem sparse_read (r : Raw) (n : Nat) :
    SQLiteHeader.readWindow? (sparse r n) = some r :=
  (SQLiteHeader.readWindow?_eq_some_iff _ _).2 ⟨by simp [sparse], by simp [sparse]⟩

example (n : Nat) : SQLiteHeader (sparse first.raw n) Target.either :=
  (SQLiteHeader.iff_mem_window (sparse_read _ _)).2 (Or.inl rfl)

end Silmaril.Formats.Sqlite.File.Header
