module

public import Silmaril.Computability.Complexity.SetThms

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Computability.Pds.Represent
open Silmaril.Logic.Arithmetic

example : P ⊆ EXPTIME := P_subset_EXPTIME

example {L : NatSet} (member : L ∈ PSPACE) : Lᶜ ∈ PSPACE :=
  PSPACE_complement member

example (L : BitSet) (bs : Bits) :
    encodeBits bs ∈ bitsNatLanguage L ↔ bs ∈ L :=
  mem_bitsNatLanguage_encodeBits L bs

example (L : ByteSet) (bs : Bytes) :
    Carrier.natCode bs ∈ bytesNatLanguage L ↔ bs ∈ L :=
  mem_bytesNatLanguage_natCode L bs

example (φ : Formula 1) : firstOrderArithmeticSet φ ∈ firstOrderArithmetic :=
  ⟨φ, rfl⟩

end Silmaril.Computability.Complexity.ClassSet
