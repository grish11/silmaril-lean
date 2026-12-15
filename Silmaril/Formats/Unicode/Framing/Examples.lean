module

import Silmaril.Formats.Unicode.Framing.Thms
import Silmaril.Formats.TextDecoder.String.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Strict explicit-endian scalar and whole-text checks. -/

namespace Silmaril.Formats.Unicode

example (cs : List Char) :
    Valid (List Blob.UTF16) (Blob.ofBytes (UTF16.encodeBytes .little cs).toByteArray) := by
  rw [← UTF16.blob_bytes_eq]
  exact Valid.of_image (Blob.Bytes.spec _).mem

example (cs : List Char) :
    Valid (List Blob.UTF32) (Blob.ofBytes (UTF32.encodeBytes .little cs).toByteArray) := by
  rw [← UTF32.blob_bytes_eq]
  exact Valid.of_image (Blob.Bytes.spec _).mem

-- On just two bytes the only candidate is one complete code unit.
private theorem no_unit16 (bs : List UInt8) (len : bs.length = 2)
    (bad : UTF16.decodeBytes .little bs = none) :
    ¬ ∃ n, Blob.ValidPrefix Blob.UTF16 bs.toByteArray n := by
  rintro ⟨n, h⟩
  have fit := h.bound
  obtain ⟨⟨c⟩, hc⟩ := h.image.exists_state
  have eq := Blob.DynSized.size_eq hc
  rw [Blob.length_ofBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.sub_zero] at eq
  change n = if c.toNat < 0x10000 then 2 else 4 at eq
  have full : n = bs.toByteArray.size := by
    have := List.size_toByteArray (l := bs)
    split at eq <;> omega
  rw [full, ByteArray.extract_zero_size] at hc
  have dec := (UTF16.scalar_image_iff c bs).1 hc
  simp [bad] at dec

-- Lone high and low surrogates.
example : ¬ ∃ n, Blob.ValidPrefix Blob.UTF16 [0, 0xd8].toByteArray n :=
  no_unit16 _ rfl (by decide +kernel)

example : ¬ ∃ n, Blob.ValidPrefix Blob.UTF16 [0, 0xdc].toByteArray n :=
  no_unit16 _ rfl (by decide +kernel)

-- Fixed width is insufficient for an out-of-range scalar.
example : ¬ ∃ n, Blob.ValidPrefix Blob.UTF32 [0, 0, 0x11, 0].toByteArray n := by
  rintro ⟨n, h⟩
  have : n = 4 := h.eq_width
  subst n
  obtain ⟨⟨c⟩, hc⟩ := h.image.exists_state
  have dec := (UTF32.scalar_image_iff c [0, 0, 0x11, 0]).1 hc
  have bad : UTF32.decodeBytes .little [0, 0, 0x11, 0] = none := by decide +kernel
  simp [bad] at dec

-- An unpaired surrogate after U+0000 invalidates the whole text.
example (cs : List Char) :
    ¬ Blob.IsImage (cs.map Blob.UTF16.mk) (Blob.ofBytes [0, 0, 0, 0xd8].toByteArray) := by
  rw [UTF16.list_image_iff]
  have bad : UTF16.decodeBytes .little [0, 0, 0, 0xd8] = none := by decide +kernel
  simp [bad]

example (s : Blob.UTF16BEString) : ¬ Blob.IsImage s (Blob.ofBytes [0xd8, 0].toByteArray) := by
  rw [UTF16BE.string_image_iff]
  have bad : UTF16.decodeBytes .big [0xd8, 0] = none := by decide +kernel
  simp [bad]

example (s : Blob.UTF32BEString) : ¬ Blob.IsImage s (Blob.ofBytes [0, 0x11, 0, 0].toByteArray) := by
  rw [UTF32BE.string_image_iff]
  have bad : UTF32.decodeBytes .big [0, 0x11, 0, 0] = none := by decide +kernel
  simp [bad]

-- Keep the Mathlib-dependent joint import in the tests. The existing monoid
-- and the lightweight scoped operations agree even at the dictionary level.
section
open scoped Silmaril.Formats.TextDecoder
example : Blob.PreservesMul String := inferInstance
example : Blob.PreservesOne String := inferInstance

open scoped Silmaril.Blob
example : (inferInstance : Mul String) = TextDecoder.stringMonoid.toMul := rfl
example : (inferInstance : One String) = TextDecoder.stringMonoid.toOne := rfl
example (s t : String) : ((s * t : String) : Blob) = (s : Blob) * (t : Blob) :=
  Blob.coe_mul s t
end

-- Audit the exported agreement laws and their transitive dependencies.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless [`Silmaril.Formats.Unicode.Framing.Thms,
        `Silmaril.Proofs.Formats.Unicode.Framing.Agreement].contains owner do continue
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked < 20 then throwError "Missing Unicode agreement laws"
  logInfo m!"Checked transitive axioms of {checked} Unicode agreement declarations"

end Silmaril.Formats.Unicode
