module

public import Init.Data.Nat.Power2.Bitwise
public import Silmaril.Prelude.Layout.Defs

/-! # Checked Rust allocation layouts

Byte counts use natural numbers. Inputs and rounded extents are bounded
by the selected target, independently of the machine running Lean.
-/

@[expose] public section
namespace Silmaril

open ScalarABI (Target)
open OffsetSet.Placement (Field alignUp)

namespace RustLayout

def usizeMax (t : Target) : Nat := 2 ^ (8 * t.pointer.size) - 1
def isizeMax (t : Target) : Nat := 2 ^ (8 * t.pointer.size - 1) - 1

/-- Even at size zero, the alignment argument must fit in a target usize. -/
abbrev Alignment (t : Target) (a : Nat) : Prop := a ≤ usizeMax t ∧ a.isPowerOfTwo

abbrev Valid (t : Target) (s a : Nat) : Prop :=
  Alignment t a ∧ alignUp s a ≤ isizeMax t

end RustLayout

/-- A possibly unpadded allocation layout. Zero-sized layouts are allowed. -/
structure RustLayout (t : Target) where
  size : Nat
  align : Nat
  valid : RustLayout.Valid t size align
  deriving DecidableEq, Repr

abbrev Rust.Layout := RustLayout

namespace RustLayout

variable {t : Target}

theorem powerOfTwo (l : RustLayout t) : l.align.isPowerOfTwo := l.valid.1.2
theorem positive (l : RustLayout t) : 0 < l.align := Nat.pos_of_isPowerOfTwo l.powerOfTwo

instance (t : Target) : ABI.Aligned t (RustLayout t) where
  size := size
  alignment := align
  positive := positive

def toField (l : RustLayout t) : Field := ABI.field t l

/-- Forget Rust's target and bounds when asking only for byte geometry. -/
instance : LayoutLike (RustLayout t) := ⟨toField⟩

def fromSizeAlign? (t : Target) (size align : Nat) : Option (RustLayout t) :=
  if h : Valid t size align then some ⟨size, align, h⟩ else none

def ofField? (t : Target) (f : Field) : Option (RustLayout t) :=
  fromSizeAlign? t f.size f.align

def ofABI? {A τ : Type _} (t : Target) (abi : A) [ABI.Aligned abi τ] (tag : τ) :
    Option (RustLayout t) :=
  ofField? t (ABI.field abi tag)

/-- Check a plan's aggregate layout. The plan retains its original rows and tags. -/
def ofPlan? {α : Type _} (t : Target) (p : ABI.Plan α) (tailPad : Bool) :
    Option (RustLayout t) :=
  fromSizeAlign? t (p.endOffset tailPad) p.alignment

/-- Check every input and the complete allocation, then return declaration-order rows.
The final allocation keeps its unpadded size unless tail padding is requested. -/
def sequence? (t : Target) (ls : List Layout) (tailPad : Bool := false) :
    Option (RustLayout t × List OffsetSet.Placement.Row) :=
  if ∀ l ∈ ls, Valid t l.size l.align then
    (fromSizeAlign? t (OffsetSet.Placement.endOffset ls tailPad)
      (OffsetSet.Placement.alignment ls)).map (·, OffsetSet.Placement.place ls)
  else none

def stride (l : RustLayout t) : Nat := alignUp l.size l.align

/-- Round the size up. The constructor already checked this extent. -/
def padToAlign (l : RustLayout t) : RustLayout t :=
  ⟨l.stride, l.align, l.valid.1, by
    apply Nat.le_trans _ l.valid.2
    exact Nat.mul_le_mul_right _ ((Nat.div_le_iff_le_mul l.positive).mpr (Nat.le_refl _))⟩

/-- Validate the requested alignment even if it is smaller than the current one. -/
def alignTo? (l : RustLayout t) (a : Nat) : Option (RustLayout t) :=
  if Alignment t a then fromSizeAlign? t l.size (max l.align a) else none

/-- Place the next field and return its offset. Leave the tail unpadded. -/
def extend? (l next : RustLayout t) : Option (RustLayout t × Nat) :=
  let span := (next.toField.at 1 l.size).span
  (fromSizeAlign? t span.stop (max l.align next.align)).map (·, span.start)

/-- Ignore the second alignment entirely. -/
def extendPacked? (l next : RustLayout t) : Option (RustLayout t) :=
  fromSizeAlign? t (l.size + next.size) l.align

/-- Include inter-element gaps only. Even an empty repetition returns the stride. -/
def repeat? (l : RustLayout t) (n : Nat) : Option (RustLayout t × Nat) :=
  if n ≤ usizeMax t then
    let size := if n = 0 then 0 else (n - 1) * l.stride + l.size
    (fromSizeAlign? t size l.align).map (·, l.stride)
  else none

def repeatPacked? (l : RustLayout t) (n : Nat) : Option (RustLayout t) :=
  if n ≤ usizeMax t then fromSizeAlign? t (n * l.size) l.align else none

/-- Rust type sizes are multiples of their alignment. Require that premise for array. -/
def array? (element : RustLayout t) (n : Nat) : Option (RustLayout t) :=
  if element.align ∣ element.size then element.repeatPacked? n else none

/-- Certifies the existing ABI observations so conversion never needs a fallback. -/
class BoundedLike (t : Target) (τ : Type _) [ABI.Aligned t τ] : Prop where
  valid : ∀ x : τ, RustLayout.Valid t (ABI.size t x) (ABI.alignment t x)

namespace BoundedLike

def toLayout {τ : Type _} (t : Target) [ABI.Aligned t τ] [BoundedLike t τ] (x : τ) :
    RustLayout t := ⟨ABI.size t x, ABI.alignment t x, valid x⟩

instance (t : Target) : BoundedLike t (RustLayout t) := ⟨RustLayout.valid⟩

theorem storage_valid (t : Target) (s : ScalarABI.Storage) :
    RustLayout.Valid t s.size s.align := by cases t <;> cases s <;> decide +kernel

instance (t : Target) : BoundedLike t ScalarABI.RustScalar := ⟨fun k => storage_valid t (t.rust k)⟩
instance (t : Target) : BoundedLike t ScalarABI.Scalar := ⟨fun k => storage_valid t (t.numeric k)⟩
instance (t : Target) : BoundedLike t ScalarABI.CScalar := ⟨fun k => storage_valid t (t.c k)⟩
instance : BoundedLike Target.x86_64SysV ScalarABI.CInt128 := ⟨fun _ => storage_valid _ .sixteen⟩

end BoundedLike
end RustLayout
end Silmaril
