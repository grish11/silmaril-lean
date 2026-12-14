module

public import Silmaril.Machine.MemInterface.V2.Sail.Observation.Thms

/-! # Store buffering as a shared WHILE outcome

Each thread writes one shared byte and independently reads the other.
The read is a guard evaluation, with skip on both branches. There are
no fences. Observe only the bytes returned by loads, in the order
of their occurrence. Stores, control, thread identifiers and propagation
are hidden.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering

open Silmaril.Semantics.While (PProgram)
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

def address (side : Bool) : BitVec 64 := if side then 1 else 0

def branch (side : Bool) : PProgram Bool UInt8 X86FenceKind :=
  .seq (.atom (.assign side (.val 1)))
    (.ite (.rel (· == ·) (.var (!side)) (.val 0)) .skip .skip)

def program : PProgram Bool UInt8 X86FenceKind := .par (branch false) (branch true)

abbrev Word := List (XEvent Thread)

/-- One byte per variable occurrence in this program. -/
def loaded : XEvent Thread → List UInt8
  | .load _ _ bs => bs.map Bridge.byteToUInt8
  | _ => []

def scOutcomes : PProgram Bool UInt8 X86FenceKind → Set (List UInt8) :=
  Observation.handler Observation.sc address Litmus.zeroMem
    (.instructions (fun _ _ => True) (fun es _ => es.flatMap loaded))

def tsoOutcomes : PProgram Bool UInt8 X86FenceKind → Set (List UInt8) :=
  Observation.handler Observation.tso address (xembed Litmus.zeroMem)
    (.instructions (fun _ s => ∀ t, s.buffer t = []) (fun es _ => es.flatMap loaded))

end Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering
