module

public import Init.Data.Float.Float

/-! # Sign independence of NaN classification through binary64 unpacking and packing -/

public section
namespace Silmaril.Proofs.Prelude.IEEE754
open Float.Model Float.Model.UnpackedFloat
local notation "fmt" => Format.binary64

private theorem nan (b : BitVec Format.binary64.numBits) :
    (UnpackedFloat.unpack fmt b).isNaN =
    decide (unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_) := by
  simp only [UnpackedFloat.unpack]
  split <;> split <;> simp_all [UnpackedFloat.isNaN]
  by_cases hm : unpackMantissa b = 0#_ <;> simp [hm]

private theorem components (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    (UnpackedFloat.unpack fmt (packComponents fmt s e m)).isNaN =
    decide (e = -1#11 ∧ m ≠ 0#52) := by
  rw [nan]
  change decide ((s.toBitVec ++ e ++ m).extractLsb' 52 11 = -1#11 ∧
    (s.toBitVec ++ e ++ m).extractLsb' 0 52 ≠ 0#52) = _
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_of_le (by decide)]
  rw [Nat.sub_self, BitVec.extractLsb'_append_eq_right]

private theorem finiteSign (s t : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    (Float.Model.pack (.finite s m e h)).isNaN =
    (Float.Model.pack (.finite t m e h)).isNaN := by
  change (UnpackedFloat.unpack fmt (UnpackedFloat.pack fmt (.finite s m e h))).isNaN =
    (UnpackedFloat.unpack fmt (UnpackedFloat.pack fmt (.finite t m e h))).isNaN
  simp only [UnpackedFloat.pack, packedInfinity]
  split <;> (try split) <;> rw [components, components]

theorem signFlip (a : UInt64) :
    (Float.Model.ofBits (a ^^^ 0x8000000000000000)).isNaN =
    (Float.Model.ofBits a).isNaN := by
  let b := a.toBitVec
  let c := b ^^^ 0x8000000000000000#64
  have he : unpackExponent (spec := fmt) c = unpackExponent (spec := fmt) b := by
    change (b ^^^ _).extractLsb' 52 11 = b.extractLsb' 52 11
    simp [BitVec.extractLsb'_xor]
  have hm : unpackMantissa (spec := fmt) c = unpackMantissa (spec := fmt) b := by
    change (b ^^^ _).extractLsb' 0 52 = b.extractLsb' 0 52
    simp [BitVec.extractLsb'_xor]
  change (Float.Model.pack (UnpackedFloat.unpack fmt c)).isNaN =
    (Float.Model.pack (UnpackedFloat.unpack fmt b)).isNaN
  simp only [UnpackedFloat.unpack, he, hm]
  split <;> split <;> (try split)
  · exact (components _ _ _).trans (components _ _ _).symm
  · rfl
  · exact (components _ _ _).trans (components _ _ _).symm
  · apply finiteSign
  · apply finiteSign

end Silmaril.Proofs.Prelude.IEEE754
