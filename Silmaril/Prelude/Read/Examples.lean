module

import Silmaril.Prelude.Read.Thms

namespace Silmaril.ReadExamples

-- A flag with either no interpretations or both Boolean interpretations.
local instance : Image Bool Bool := ⟨fun s _ => s = true⟩
local instance : Image Nat Nat := Image.ofFn id
local instance : Canon Nat Nat := Canon.ofFn id

example : ¬ IsAtom Bool true := fun h => Bool.noConfusion (h.unique (v := true) (w := false) rfl rfl)
example : ¬ ValEq Bool true true := fun h =>
  Bool.noConfusion (h.1.unique (v := true) (w := false) rfl rfl)

example (R : ReadRange Bool Bool) : ReadAll R false false := fun _ h => Bool.noConfusion h
example (R : ReadRange Bool Bool) : ¬ Read R false true := fun ⟨_, h, _⟩ => Bool.noConfusion h
example (R : ReadRange Bool Bool) : ¬ ReadBoth R false false :=
  fun h => let ⟨_, hv⟩ := h.2.exists_image; Bool.noConfusion hv

-- A deterministic read need not have a deterministic input.
example : ReadBoth (fun (_ : Bool) (n : Nat) => n = 3) true 3 :=
  ⟨fun _ _ => ⟨3, ⟨rfl, fun _ h => h⟩, Canon.image 3⟩, ⟨false, rfl⟩⟩

-- The range is undefined at false. It still gives an existential read.
private def partialRange : ReadRange Bool Nat := fun b n => b = true ∧ n = 3

example : Read partialRange true 3 :=
  ⟨true, rfl, 3, ⟨⟨rfl, rfl⟩, fun _ h => h.2⟩, Canon.image 3⟩

example : ¬ ReadAll partialRange true 3 := fun h =>
  let ⟨_, hr, _⟩ := h false rfl
  Bool.noConfusion hr.1.1

-- An ambiguous range or an ambiguous output prevents a read.
example : ¬ Read (fun (_ : Bool) (_ : Nat) => True) true 3 := fun ⟨_, _, _, h, _⟩ =>
  Nat.noConfusion ((h.2 0 trivial).trans (h.2 1 trivial).symm)

example : ¬ Read (fun (_ : Bool) (b : Bool) => b = false) true true := fun ⟨_, _, _, _, h⟩ =>
  Bool.noConfusion ((h.only (w := true) rfl).trans (h.only (w := false) rfl).symm)

end Silmaril.ReadExamples
