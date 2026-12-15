module

public import Silmaril.Prelude.OffsetSet.Placement.Defs

/-! # Alignment requirements and aligned byte offsets -/

@[expose] public section
namespace Silmaril

/-- Positive byte count. A stronger alignment must be a multiple of a weaker one. -/
structure Alignment where
  val : Nat
  positive : 0 < val
  deriving DecidableEq, Repr

namespace Alignment

instance : LE Alignment := ⟨fun a b => a.val ∣ b.val⟩
instance (a b : Alignment) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ∣ b.val))

def ofNat? (n : Nat) : Option Alignment :=
  if h : 0 < n then some ⟨n, h⟩ else none

def one : Alignment := ⟨1, by decide⟩

/-- Least common strengthening, including for incomparable requirements. -/
def join (a b : Alignment) : Alignment :=
  ⟨a.val.lcm b.val, Nat.lcm_pos a.positive b.positive⟩

abbrev Aligned (a : Alignment) (offset : Nat) : Prop := a.val ∣ offset

def alignUp (a : Alignment) (offset : Nat) : Nat :=
  OffsetSet.Placement.alignUp offset a.val

end Alignment

/-- Power-of-two alignment, represented by its base-two exponent. -/
structure Alignment2 where
  log2 : Nat
  deriving DecidableEq, Repr

namespace Alignment2

def val (a : Alignment2) : Nat := 2 ^ a.log2

def toAlignment (a : Alignment2) : Alignment := ⟨a.val, Nat.two_pow_pos _⟩

instance : Coe Alignment2 Alignment := ⟨toAlignment⟩
instance : LE Alignment2 := ⟨fun a b => a.log2 ≤ b.log2⟩
instance (a b : Alignment2) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.log2 ≤ b.log2))

def ofNat? (n : Nat) : Option Alignment2 :=
  if 2 ^ n.log2 = n then some ⟨n.log2⟩ else none

end Alignment2

/-- An offset certified to meet an alignment requirement. -/
abbrev AlignedNat (a : Alignment) := {n : Nat // a.Aligned n}

namespace AlignedNat

def ofNat? (a : Alignment) (n : Nat) : Option (AlignedNat a) :=
  if h : a.Aligned n then some ⟨n, h⟩ else none

def roundUp (a : Alignment) (n : Nat) : AlignedNat a :=
  ⟨a.alignUp n, Nat.dvd_mul_left _ _⟩

def weaken {a b : Alignment} (x : AlignedNat b) (h : a ≤ b) : AlignedNat a :=
  ⟨x.val, Nat.dvd_trans h x.property⟩

end AlignedNat
end Silmaril
