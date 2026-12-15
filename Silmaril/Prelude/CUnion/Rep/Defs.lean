module

public import Silmaril.Prelude.Pun.Defs

/-! # Union representations

An arm is a projection from the complete Lean value. Arm recovery can
depend on the whole image or on a fixed, bounded slice. Neither recovers
payloads unless the model is also injective within each arm.
-/

@[expose] public section
namespace Silmaril.CUnion
open LayoutRep
universe u v
variable {T : Type u} {ι : Type v} {g : T → Layout} {l : Layout}

/-- Different arms share no valid image. -/
def Disjoint (m : Model T g) (arm : T → ι) : Prop :=
  ∀ {x y}, Pun m m x y → arm x = arm y

structure Discriminator (m : Model T g) (arm : T → ι) where
  read : ByteArray → Option ι
  recovers : ∀ {x b}, m.valid x b → read b = some (arm x)

/-- Decode a certified integer tag, then invert its code table. Neither
a code table alone nor one distinguished byte image establishes recovery. -/
def Discriminator.ofCode {κ : Type} {m : Model T g} (arm : T → ι)
    (encode : ι → κ) (decode : κ → Option ι) (inverse : ∀ i, decode (encode i) = some i)
    (code : Discriminator m (encode ∘ arm)) : Discriminator m arm where
  read b := (code.read b).bind decode
  recovers h := by rw [code.recovers h]; exact inverse _

/-- Only these bytes are passed to the reader. Width and offset are
constant across values. Outside the valid relation no recovery is promised. -/
structure FixedTag (m : Model T g) (arm : T → ι) where
  offset : Nat
  size : Nat
  fits : ∀ x, offset + size ≤ (g x).size
  read : ByteArray → Option ι
  recovers : ∀ {x b}, m.valid x b → read (b.extract offset (offset + size)) = some (arm x)

def FixedTag.discriminator {m : Model T g} {arm : T → ι} (d : FixedTag m arm) :
    Discriminator m arm :=
  ⟨fun b => d.read (b.extract d.offset (d.offset + d.size)), d.recovers⟩

/-- View equality preserves both the complete language of images and
the in-range data mask. Out-of-range mask bits are unobservable. -/
def observations (m : Fixed T l) : Setoid T where
  r x y := m.valid x = m.valid y ∧ m.meaningful x = m.meaningful y
  iseqv := ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h k => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩

abbrev View (m : Fixed T l) := Quotient (observations m)

def view (m : Fixed T l) (x : T) : View m := Quotient.mk _ x

def View.valid (m : Fixed T l) : View m → ByteArray → Prop :=
  Quotient.lift m.valid fun _ _ h => h.1

def View.mask (m : Fixed T l) : View m → Nat → Bool :=
  Quotient.lift m.meaningful fun _ _ h => h.2

end Silmaril.CUnion
