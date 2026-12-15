module

public import Silmaril.Prelude.Niche.Defs

public section
namespace Silmaril.Proofs.Prelude.Niche

universe u
variable {T : Type u} {p : T → Prop} [Blob.Image T] [Blob.Bytes T] [Blob.Sized T]

theorem isNiche_iff (b : ByteArray) :
    IsNiche T b ↔ b.size = Blob.width T ∧ ∀ x : T, Blob.bytes x ≠ b := by
  have eq (x : T) : Blob.IsImage x (Blob.ofBytes b) ↔ Blob.bytes x = b :=
    ((Blob.Bytes.spec x).iff_eq _).trans (Blob.ofBytes_inj.trans eq_comm)
  simp only [IsNiche, eq]

theorem restricted [Blob.Decoder (ByteStruct.codec T)] (v : T) :
    IsNiche (Restricted T p) (Blob.bytes v) ↔ ¬p v := by
  rw [isNiche_iff]
  constructor
  · exact fun h ok => h.2 ⟨v, ok⟩ rfl
  · intro bad
    refine ⟨Blob.bytes_size v, fun x e => ?_⟩
    have eq : x.value = v := Blob.Decoder.encode_injective (codec := ByteStruct.codec T) e
    exact bad (eq ▸ x.allowed)

omit [Blob.Sized T] in
theorem decode_restricted [DecidablePred p] [Blob.Decoder (ByteStruct.codec T)]
    (b : ByteArray) (x : Restricted T p) :
    ByteStruct.decode? (Restricted T p) b = some x ↔ ByteStruct.decode? T b = some x.value := by
  change (ByteStruct.decode? T b).bind Restricted.of? = some x ↔ _
  constructor
  · intro h
    obtain ⟨v, hv, hx⟩ := Option.bind_eq_some_iff.mp h
    unfold Restricted.of? at hx
    split at hx
    · cases Option.some.inj hx
      exact hv
    · contradiction
  · intro h
    simp [h, Restricted.of?, x.allowed]

theorem decode_char (b : ByteArray) (c : Char) :
    ByteStruct.decode? Char b = some c ↔ Blob.bytes c = b := by
  change (ByteStruct.decode? UInt32 b).bind ScalarChar.ofWord? = some c ↔ _
  constructor
  · intro h
    obtain ⟨v, hv, hc⟩ := Option.bind_eq_some_iff.mp h
    unfold ScalarChar.ofWord? at hc
    split at hc
    · cases Option.some.inj hc
      exact (ByteStruct.IntegerLE.decode_eq_some b v).mp hv
    · contradiction
  · rintro rfl
    exact ByteStruct.decode_bytes c

end Silmaril.Proofs.Prelude.Niche
