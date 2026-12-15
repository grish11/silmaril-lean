module

public import Silmaril.Elf.Link.Storeld.Example.ABI.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.X86
open Silmaril.Elf.Link.Dyn.Proc (PState)

def counterInstruction : Ext.Instr :=
  .aluI8 .q .add (.mem (Ext.Mem.ofRip 0x1bf8)) 1

def counterStub : Stub :=
  ⟨0x408, ⟨0, 0, codeOffset, 259, DynElf.nm "result"⟩, 0xbf1, false⟩

def counterInvariant (s : PState) : Prop := ∃ n, counterValue s = some n


end Silmaril.Elf.Link.Storeld.Example
