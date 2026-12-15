module

public import Silmaril.Machine.VirtualAddress.Pointer.Defs
public import Silmaril.Machine.VirtualAddress.Thms
public import Silmaril.Prelude.Niche.Thms
public import Silmaril.Prelude.Blob.Bytemuck.Thms

/-! # Exact pointer word checks and fixed-width exclusions -/

@[expose] public section
namespace Silmaril.Machine.VirtualAddress.Ptr

variable {w : Width} {p : Part} {e : Endpoints} {n : Bool}

theorem ofUInt64?_isSome (r : UInt64) :
    (ofUInt64? r : Option (Ptr w p e n)).isSome ↔ accept w p e n r := by
  simp [ofUInt64?, Restricted.of?]

theorem canonical_nullable (r : UInt64) :
    accept w .both .full true r ↔ (r.toBitVec.setWidth w.bits).signExtend 64 = r.toBitVec := by
  rw [← canonical_iff_signExtend]
  by_cases h : r = 0
  · subst r; cases w <;> decide
  · simp [accept, h, Endpoints.allows, Canonical]

theorem isNiche_word_iff (r : UInt64) :
    IsNiche (Ptr w p e n) (Blob.bytes r) ↔ ¬accept w p e n r :=
  Restricted.isNiche_bytes_iff r

theorem decode_word (r : UInt64) :
    ByteStruct.decode? (Ptr w p e n) (Blob.bytes r) = ofUInt64? r := by
  change (ByteStruct.decode? UInt64 (Blob.bytes r)).bind Restricted.of? = _
  simp [ofUInt64?]

@[simp] theorem of_toNonNull (x : Ptr w p e false) : ofNonNull x.toNonNull = x := rfl
@[simp] theorem to_ofNonNull (x : NonNull (Ptr w p e true)) : (ofNonNull x).toNonNull = x := rfl

theorem bytes_toNonNull (x : Ptr w p e false) : Blob.bytes x.toNonNull = Blob.bytes x := rfl

instance : Nonempty (Ptr w p e false) := by
  refine ⟨⟨if p = .high then -2 else 1, ?_⟩⟩
  cases w <;> cases p <;> cases e <;> decide

instance : Nonempty (Ptr w p e true) := ⟨Null.null⟩

instance : Nonempty (NonNull (Ptr w p e true)) :=
  by obtain ⟨x⟩ := (inferInstance : Nonempty (Ptr w p e false)); exact ⟨x.toNonNull⟩

instance : HasNiche (Ptr w p e false) := Restricted.niche 0 (by simp [accept])

-- Zero is valid here. Choose a word in the other half or the canonical gap.
instance : HasNiche (Ptr w .low e true) :=
  Restricted.niche (-1) (by cases w <;> cases e <;> decide)

instance : HasNiche (Ptr w .high e true) :=
  Restricted.niche 1 (by cases w <;> cases e <;> decide)

instance : HasNiche (Ptr .w48 .both e true) :=
  Restricted.niche 0x0000800000000000 (by cases e <;> decide)

instance : HasNiche (Ptr .w57 .both e true) :=
  Restricted.niche 0x0100000000000000 (by cases e <;> decide)

instance : HasNiche VPtr64Interior? := Restricted.niche (-1) (by decide)

/-- The two halves meet at width 64. Every word, including zero, is admitted. -/
def full64 (r : UInt64) : VPtr64? :=
  ⟨r, if h : r = 0 then .inl ⟨h, rfl⟩ else .inr ⟨h, canonical64 r, .inl rfl⟩⟩

theorem full64_no_niche (b : ByteArray) : ¬IsNiche VPtr64? b := by
  intro h
  obtain ⟨r, hr⟩ := Blob.Pod.surjective (S := UInt64) b h.1
  exact ((isNiche_iff b).1 h).2 (full64 r) hr

end Silmaril.Machine.VirtualAddress.Ptr
