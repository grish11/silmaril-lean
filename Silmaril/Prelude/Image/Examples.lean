module

import Silmaril.Prelude.Image.Thms

namespace Silmaril.ImageExamples

-- Two different missing states have the same empty set of images.
local instance : Image Nat Nat := ⟨fun s v => 2 ≤ s ∧ v = s⟩
local instance : Setoid Nat := ⟨Eq, Eq.refl, Eq.symm, Eq.trans⟩

example : IsAtom Nat 0 := ⟨fun h k => h.2.trans k.2.symm⟩
example : ¬ IsCanon Nat 0 := fun h => by obtain ⟨_, hv, _⟩ := h.exists_image; omega
example : ImageEq Nat 0 1 := by
  intro v
  change (2 ≤ 0 ∧ v = 0) ↔ (2 ≤ 1 ∧ v = 1)
  omega

local instance : Image.Agrees Nat Nat (HasImage Nat) where
  respects := fun _ _ e => by cases e; exact ImageEq.refl _
  reflects := fun ha _ h =>
    let ⟨v, hv⟩ := ha.exists_image
    hv.2.symm.trans ((h v).1 hv).2

example (s t : Nat) (hs : HasImage Nat s) (ht : HasImage Nat t) :
    s = t ↔ ImageEq Nat s t := Image.agrees_iff hs ht

-- The value universe need not coincide with either carrier's universe.
local instance : Image Type Unit := Image.ofFn fun _ => Nat
local instance : Canon Type Unit := Canon.ofFn fun _ => Nat

example : HasImage Type () := inferInstance
example : IsAtom Type () := inferInstance
example : CanonImage () (canon Type ()) := inferInstance

end Silmaril.ImageExamples
