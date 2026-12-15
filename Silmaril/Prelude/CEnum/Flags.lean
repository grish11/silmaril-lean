module

public import Silmaril.Prelude.CEnum.Defs

/-! # C bitflags

An exhaustive list of one-bit tags names the known bits. A collection
stores the whole integer, so editing a known flag preserves unknown bits.
-/

@[expose] public section
namespace Silmaril

universe u

/-- Bit operations take place in a fixed-width word, including the sign bit. -/
class CFlags (T : Type u) [CEnum T] where
  width : Nat
  bits : CEnum.Code T → BitVec width
  word : BitVec width → CEnum.Code T
  bits_word (b : BitVec width) : bits (word b) = b
  word_bits (c : CEnum.Code T) : word (bits c) = c
  tags : List (CEnum.Tag T)
  complete (t : CEnum.Tag T) : t ∈ tags
  single (t : CEnum.Tag T) : (bits (CEnum.encode t)).toNat.isPowerOfTwo

namespace CFlags

variable {T : Type u} [CEnum T] [CFlags T]

def mask (t : CEnum.Tag T) : BitVec (width T) := bits (CEnum.encode t)

def maskList (ts : List (CEnum.Tag T)) : BitVec (width T) :=
  ts.foldr (fun t w => mask t ||| w) 0

def knownMask (T : Type u) [CEnum T] [CFlags T] : BitVec (width T) := maskList tags

/-- An open collection. The empty set is zero. Composite masks are sets of flags. -/
structure Set (T : Type u) [CEnum T] [CFlags T] where
  toInt : CEnum.Code T

namespace Set

instance [DecidableEq (CEnum.Code T)] : DecidableEq (Set T) := fun x y =>
  decidable_of_iff (x.toInt = y.toInt) ⟨congrArg Set.mk, congrArg toInt⟩

def ofInt (c : CEnum.Code T) : Set T := ⟨c⟩

def ofBits (b : BitVec (width T)) : Set T := ⟨word b⟩

def toBits (s : Set T) : BitVec (width T) := bits s.toInt

def contains (s : Set T) (t : CEnum.Tag T) : Bool := s.toBits &&& mask t == mask t

def insert (s : Set T) (t : CEnum.Tag T) : Set T := ofBits (s.toBits ||| mask t)

def erase (s : Set T) (t : CEnum.Tag T) : Set T := ofBits (s.toBits &&& ~~~mask t)

def union (s r : Set T) : Set T := ofBits (s.toBits ||| r.toBits)

def ofList (ts : List (CEnum.Tag T)) : Set T := ofBits (maskList ts)

def toList (s : Set T) : List (CEnum.Tag T) := (tags (T := T)).filter s.contains

def known (s : Set T) : Set T := ofBits (s.toBits &&& knownMask T)

def unknown (s : Set T) : Set T := ofBits (s.toBits &&& ~~~knownMask T)

/-- Strict conversion rejects any unknown bit. It imposes no API-specific combination rules. -/
def ofInt? (c : CEnum.Code T) : Option (Set T) :=
  let s := ofInt c
  if s.unknown.toBits = 0 then some s else none

instance : CoeOut (Set T) (CEnum.Code T) := ⟨toInt⟩
instance [CLayout.HasType (CEnum.Code T)] : CLayout.HasType (Set T) :=
  ⟨CLayout.HasType.ty (CEnum.Code T)⟩

end Set

/-- A finite enum table supplies coverage from its decoder round trip. -/
theorem complete_ofList {α β : Type} [DecidableEq β] (code : α → β) (ts : List α)
    (h : ∀ a, CEnum.lookup code ts (code a) = some a) (t : α) : t ∈ ts :=
  List.mem_of_find?_eq_some (h t)

end CFlags
end Silmaril
