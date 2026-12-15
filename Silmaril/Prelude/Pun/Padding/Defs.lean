module

public import Silmaril.Prelude.Pun.Thms
public import Silmaril.Prelude.LayoutRep.Thms

/-! # Padding as part of a value

A stored or constrained byte is marked in the new model. The original
model still decides which bytes to store, including for a dynamic variant.
-/

@[expose] public section
namespace Silmaril
open LayoutRep

universe u v
variable {T : Type u} {A : Type v} {g : T → Layout}

namespace Pun

variable (m : Model T g)

/-- Exactly the free, in-bounds bytes of this value. -/
abbrev Slot (x : T) := {i : Nat // i < (g x).size ∧ m.mask x i = false}

structure WithPadding where
  value : T
  padding : Slot m value → UInt8

structure WithZeros extends WithPadding m where
  zero : ∀ i, padding i = 0

variable {m}

def WithZeros.of (x : T) : WithZeros m := ⟨⟨x, fun _ => 0⟩, fun _ => rfl⟩

namespace WithPadding

def byte (x : WithPadding m) (i : Nat) : UInt8 :=
  if h : i < (g x.value).size ∧ m.mask x.value i = false then x.padding ⟨i, h⟩ else 0

/-- Save the exact padding of a particular valid image. -/
def capture (x : T) (b : ByteArray) (h : m.valid x b) : WithPadding m :=
  ⟨x, fun i => b.data[i.val]'(Nat.lt_of_lt_of_eq i.property.1 (m.size_eq h).symm)⟩

def Valid (x : WithPadding m) (b : ByteArray) : Prop :=
  m.valid x.value b ∧ ∀ i : Slot m x.value, b.data[i.val]? = some (x.padding i)

theorem fill_mem (x : WithPadding m) {b : ByteArray} (h : m.valid x.value b) :
    x.Valid (fill (m.mask x.value) x.byte b) := by
  refine ⟨fill_valid _ h, fun i => ?_⟩
  rw [fill_at _ _ _ ((m.size_eq h).symm ▸ i.property.1)]
  simp [byte, i.property.1, i.property.2]

def model (m : Model T g) : Model (WithPadding m) (fun x => g x.value) where
  valid := Valid
  mask _ _ := true
  nonempty x := let ⟨_, h⟩ := m.nonempty x.value; ⟨_, x.fill_mem h⟩
  size_eq h := m.size_eq h.1
  padding_irrel h sz eq := agree_all sz eq ▸ h

instance [s : Selector m] : Selector (model m) where
  encode x := fill (m.mask x.value) x.byte (s.encode x.value)
  mem x := x.fill_mem (s.mem _)

end WithPadding

instance : LayoutLike (WithPadding m) := ⟨fun x => g x.value⟩
instance : HasDynamicLayoutRep (WithPadding m) := ⟨WithPadding.model m⟩

def WithZeros.model (m : Model T g) : Model (WithZeros m) (fun x => g x.value) :=
  (WithPadding.model m).comap WithZeros.toWithPadding

instance : LayoutLike (WithZeros m) := ⟨fun x => g x.value⟩
instance : HasDynamicLayoutRep (WithZeros m) := ⟨WithZeros.model m⟩

instance [Selector m] : Selector (WithZeros.model m) :=
  (inferInstance : Selector (WithPadding.model m)).comap WithZeros.toWithPadding

end Pun

/-- The padding fields are indexed by the default model. -/
abbrev Padded (T : Type u) [HasLayout T] [HasLayoutRep T] := Pun.WithPadding (layoutRep T)
abbrev Zeroized (T : Type u) [HasLayout T] [HasLayoutRep T] := Pun.WithZeros (layoutRep T)

abbrev PaddedIn (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutRepIn abi T] :=
  Pun.WithPadding (layoutRepIn abi T)
abbrev ZeroizedIn (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutRepIn abi T] :=
  Pun.WithZeros (layoutRepIn abi T)

section Fixed
variable {l : Layout} {m : Fixed T l}

instance : HasLayout (Pun.WithPadding m) := ⟨l⟩
instance : HasLayoutRep (Pun.WithPadding m) := ⟨Pun.WithPadding.model m⟩
instance : HasLayout (Pun.WithZeros m) := ⟨l⟩
instance : HasLayoutRep (Pun.WithZeros m) := ⟨Pun.WithZeros.model m⟩
instance [Selector m] : Selector (layoutRep (Pun.WithPadding m)) :=
  inferInstanceAs (Selector (Pun.WithPadding.model m))
instance [Selector m] : Selector (layoutRep (Pun.WithZeros m)) :=
  inferInstanceAs (Selector (Pun.WithZeros.model m))
end Fixed

section Profile
variable {abi : A} [HasLayoutIn abi T] [HasLayoutRepIn abi T]

instance : HasLayoutIn abi (PaddedIn abi T) := ⟨layoutIn abi T⟩
instance : HasLayoutRepIn abi (PaddedIn abi T) := ⟨Pun.WithPadding.model (layoutRepIn abi T)⟩
instance : HasLayoutIn abi (ZeroizedIn abi T) := ⟨layoutIn abi T⟩
instance : HasLayoutRepIn abi (ZeroizedIn abi T) := ⟨Pun.WithZeros.model (layoutRepIn abi T)⟩
instance [Selector (layoutRepIn abi T)] : Selector (layoutRepIn abi (PaddedIn abi T)) :=
  inferInstanceAs (Selector (Pun.WithPadding.model (layoutRepIn abi T)))
instance [Selector (layoutRepIn abi T)] : Selector (layoutRepIn abi (ZeroizedIn abi T)) :=
  inferInstanceAs (Selector (Pun.WithZeros.model (layoutRepIn abi T)))
end Profile

/-- One value, one valid image. All bytes are constrained to zero. -/
structure ZeroBytes (l : Layout) where

/-- Quotient of the width-correct byte arrays by the universal relation. -/
structure AnyBytes (l : Layout) where
  bytes : Quot (fun (_ _ : {b : ByteArray // b.size = l.size}) => True)

variable {l : Layout}

def AnyBytes.ofBytes (b : ByteArray) (h : b.size = l.size) : AnyBytes l := ⟨Quot.mk _ ⟨b, h⟩⟩

instance : Subsingleton (AnyBytes l) :=
  ⟨fun ⟨x⟩ ⟨y⟩ => congrArg AnyBytes.mk
    (Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => Quot.sound trivial)⟩

def ZeroBytes.image (l : Layout) : ByteArray := ⟨Array.replicate l.size 0⟩

instance : Subsingleton (ZeroBytes l) := ⟨fun _ _ => rfl⟩
instance : Inhabited (ZeroBytes l) := ⟨⟨⟩⟩
instance : Inhabited (AnyBytes l) := ⟨.ofBytes (ZeroBytes.image l) Array.size_replicate⟩
instance : HasLayout (ZeroBytes l) := ⟨l⟩
instance : HasLayout (AnyBytes l) := ⟨l⟩

instance : HasLayoutRep (ZeroBytes l) where
  model := .ofBytes _ (fun _ => ZeroBytes.image l) (fun _ => Array.size_replicate)

instance : HasLayoutRep (AnyBytes l) where
  model.valid _ b := b.size = l.size
  model.mask _ _ := false
  model.nonempty _ := ⟨ZeroBytes.image l, Array.size_replicate⟩
  model.size_eq h := h
  model.padding_irrel h sz _ := sz.trans h

instance : Selector (layoutRep (ZeroBytes l)) := ⟨fun _ => ZeroBytes.image l, fun _ => rfl⟩
instance : Selector (layoutRep (AnyBytes l)) :=
  ⟨fun _ => ZeroBytes.image l, fun _ => Array.size_replicate⟩

end Silmaril
