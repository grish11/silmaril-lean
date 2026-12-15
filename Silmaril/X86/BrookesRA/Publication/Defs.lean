module

public import Silmaril.Semantics.BrookesRA.Publication.Thms
public import Silmaril.X86.MemoryModel.Lattice.Thms

/-! The two reads-from choices for the one-byte publication race.
Bit vectors appear only at the existing x86 event and observation boundary. -/

@[expose] public section

namespace Silmaril.X86.BrookesRA.Publication

open MemoryModel.Axiomatic

def candidate (v : UInt8) (published : Bool) : Exec where
  evs := [{ tid := 0, pos := 0, act := .write, addr := 0, size := 1, data := [v.toBitVec] },
          { tid := 1, pos := 0, act := .read, addr := 0, size := 1 }]
  rf := fun r a => if published && r == 1 && a == 0 then some 0 else none
  co := fun a => if a == 0 then [0] else []

def read (x : Exec) : UInt8 := UInt8.ofBitVec (x.readByte (fun _ => 0) 1 0)

def finalValue (x : Exec) : UInt8 := UInt8.ofBitVec (x.finalByte (fun _ => 0) 0)

end Silmaril.X86.BrookesRA.Publication
