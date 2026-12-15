module

public import Silmaril.Prelude.LayoutRep.Defs

/-! # Punning by a common valid byte image

All relations are on values, including the masks of active variants. No
selector, alignment equality, decoder or language-level access is assumed.
-/

@[expose] public section
namespace Silmaril
universe u v w
variable {S : Type u} {T : Type v} {A : Type w} {gs : S → Layout} {gt : T → Layout}
variable (s : LayoutRep.Model S gs) (t : LayoutRep.Model T gt)

/-- Some complete image represents both values. Its padding is unrestricted. -/
def Pun (x : S) (y : T) : Prop := ∃ b, s.valid x b ∧ t.valid y b

namespace Pun

/-- Every marked target byte was marked in the source. -/
def Compatible (x : S) (y : T) : Prop :=
  Pun s t x y ∧ ∀ i, i < (gs x).size → t.mask y i = true → s.mask x i = true

/-- Same meaningful bytes in both directions. Out-of-range mask bits are ignored. -/
def Conservative (x : S) (y : T) : Prop :=
  Pun s t x y ∧ ∀ i, i < (gs x).size → s.mask x i = t.mask y i

/-- Replace exactly the unmarked bytes, preserving the complete image width. -/
def fill (mask : Nat → Bool) (pad : Nat → UInt8) (b : ByteArray) : ByteArray :=
  ⟨Array.ofFn fun i : Fin b.data.size => if mask i then b.data[i.val] else pad i⟩

/-- Clear unmarked bytes of an image. Never repair or reinterpret marked bits. -/
def clear (mask : Nat → Bool) (b : ByteArray) : ByteArray :=
  fill mask (fun _ => 0) b

/-- Zero the source padding before testing target validity. -/
def Zeroizing (x : S) (y : T) : Prop :=
  ∃ b, s.valid x b ∧ t.valid y (clear (s.mask x) b)

/-- A nonempty domain and at least one target for each source value. -/
class Total (R : S → T → Prop) : Prop where
  domain : Nonempty S
  exists_target : ∀ x, ∃ y, R x y

/-- All plain puns respect mask inclusion, and every source has a plain pun. -/
class AlwaysCompatible : Prop extends Total (Pun s t) where
  compatible : ∀ {x y}, Pun s t x y → Compatible s t x y

class AlwaysConservative : Prop extends Total (Pun s t) where
  conservative : ∀ {x y}, Pun s t x y → Conservative s t x y

/-- Uniqueness in both directions, possibly undefined on some or all inputs. -/
structure PartialInjection (R : S → T → Prop) : Prop where
  functional : ∀ {x y z}, R x y → R x z → y = z
  injective : ∀ {x y z}, R x z → R y z → x = y

/-- The relation itself is the graph of a total injection. -/
class Injection (R : S → T → Prop) : Prop extends Total R, PartialInjection R

class Bijection (R : S → T → Prop) : Prop extends Injection R where
  surjective : ∀ y, ∃ x, R x y

end Pun

section Dynamic
variable [LayoutLike S] [HasDynamicLayoutRep S] [LayoutLike T] [HasDynamicLayoutRep T]

abbrev dynamicPun (x : S) (y : T) : Prop :=
  Pun HasDynamicLayoutRep.model HasDynamicLayoutRep.model x y

end Dynamic

section Default
variable [HasLayout S] [HasLayoutRep S] [HasLayout T] [HasLayoutRep T]

abbrev pun (x : S) (y : T) : Prop := Pun (layoutRep S) (layoutRep T) x y
abbrev compatiblePun (x : S) (y : T) : Prop := Pun.Compatible (layoutRep S) (layoutRep T) x y
abbrev conservativePun (x : S) (y : T) : Prop := Pun.Conservative (layoutRep S) (layoutRep T) x y
abbrev zeroizingPun (x : S) (y : T) : Prop := Pun.Zeroizing (layoutRep S) (layoutRep T) x y

end Default

section Profile
variable (abi : A) [HasLayoutIn abi S] [HasLayoutRepIn abi S]
  [HasLayoutIn abi T] [HasLayoutRepIn abi T]

abbrev punIn (x : S) (y : T) : Prop := Pun (layoutRepIn abi S) (layoutRepIn abi T) x y
abbrev compatiblePunIn (x : S) (y : T) : Prop :=
  Pun.Compatible (layoutRepIn abi S) (layoutRepIn abi T) x y
abbrev conservativePunIn (x : S) (y : T) : Prop :=
  Pun.Conservative (layoutRepIn abi S) (layoutRepIn abi T) x y
abbrev zeroizingPunIn (x : S) (y : T) : Prop :=
  Pun.Zeroizing (layoutRepIn abi S) (layoutRepIn abi T) x y

end Profile
end Silmaril
