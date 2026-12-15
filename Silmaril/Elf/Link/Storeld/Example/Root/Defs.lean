module

public import Silmaril.Elf.Link.Storeld.Example.ABI.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.X86

def rootStub : Stub :=
  ⟨codeOffset, ⟨0, 0, codeOffset, 251, DynElf.nm "increment"⟩, 0xbf9, false⟩

def rootComponent : Component rootImage rootBase :=
  ⟨trivialLibrary rootImage rootBase, fun _ _ => Iff.rfl,
    fun _ => counterContract, fun _ _ => counterContract⟩

end Silmaril.Elf.Link.Storeld.Example
