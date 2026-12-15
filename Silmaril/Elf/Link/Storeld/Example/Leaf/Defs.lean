module

public import Silmaril.Elf.Link.Storeld.Example.ABI.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.X86

def leafComponent : Component leafImage leafBase :=
  ⟨trivialLibrary leafImage leafBase, fun _ _ => Iff.rfl,
    fun _ => leafContract, fun _ _ => leafContract⟩

end Silmaril.Elf.Link.Storeld.Example
