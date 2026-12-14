module

import Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Thms

/-! A fixed schedule, starting with zeroed memory and empty FIFOs. The reader
finishes only if it sees zero. In TSO the writer may still be buffered. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.ByteWhile

open Silmaril.Semantics.While (PProgram)
open Silmaril.X86.MemoryModel.Tso V2.X86
open While (Thread)
open Control (Tick)

private def addr (_ : Unit) : BitVec 64 := 0
private def race : PProgram Unit UInt8 X86FenceKind :=
  .par (.atom (.assign () (.val 1)))
    (.ite (.rel (· == ·) (.var ()) (.val 0)) .skip (.whileDo (.lit true) .skip))

private def wr : Tick Thread (XEvent Thread) := .effect [false] (.store [false] 0 [1])
private def rd : Tick Thread (XEvent Thread) := .effect [true] (.load [true] 0 [0])
private def trace := [wr, rd, .silent [false], .silent [true], .silent []]

private def zero : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩
private def pending := enqueue (xembed Litmus.zeroMem) [false] 0 [1]

private theorem controlRun :
    (While.program x86Interface).schedule.MTr (parallel (x86 addr) race) trace .skip :=
  .stepL ⟨_, _, ⟨_, rfl, rfl⟩, .store 1 ⟨writeAcc, 0, ()⟩ rfl (fun _ => 1) Fin.elim0⟩
    (.stepL ⟨_, _, ⟨_, rfl, rfl⟩, .load 1 ⟨readAcc, 0, ()⟩ rfl zero⟩
      (.stepL rfl (.stepL rfl (.stepL rfl .refl))))

private theorem buffered :
    (Control.memory XWeakStep XFlush).MTr (xembed Litmus.zeroMem) trace pending :=
  .stepL ⟨rfl, _, _, .refl, .store .., .refl⟩
    (.stepL ⟨rfl, _, _, .refl, .load _ _ _ _ rfl, .refl⟩
      (.stepL rfl (.stepL rfl (.stepL rfl .refl))))

example : ((While.program x86Interface).run Control.tso XFlush).MTr
    (parallel (x86 addr) race, xembed Litmus.zeroMem) trace (.skip, pending) :=
  (tso_complete ..).mpr ⟨controlRun, buffered⟩

private theorem impossible (s : Mem) :
    ¬ (Control.memory SCStep Control.noEnv).MTr Litmus.zeroMem trace s := by
  intro h
  obtain ⟨_, ⟨_, w⟩, tail⟩ := Cslib.LTS.MTr.cons_iff.mp h
  obtain ⟨_, ⟨_, r⟩, _⟩ := Cslib.LTS.MTr.cons_iff.mp tail
  cases w
  cases r with | load _ _ _ h => contradiction

example (s : Mem) : ¬ ((While.program x86Interface).run Control.sc Control.noEnv).MTr
    (parallel (x86 addr) race, Litmus.zeroMem) trace (.skip, s) :=
  fun h => impossible s ((sc_complete ..).mp h).2

-- A weak MFENCE can execute with a pending store by propagating it first.
private def barrier : PProgram Unit UInt8 X86FenceKind := .atom (.extra .mfence)
private def fenceTrace : List (Tick Thread (XEvent Thread)) :=
  [.effect [] (.fence []), .silent []]

example (s u : XState Thread) (hs : XFlushes s u) (empty : u.buffer [] = []) :
    ((While.program x86Interface).run Control.tso XFlush).MTr
      (parallel (x86 addr) barrier, s) fenceTrace (.skip, u) :=
  (tso_complete ..).mpr
    ⟨.stepL ⟨_, _, ⟨_, rfl, rfl⟩, .fence⟩ (.stepL rfl .refl),
      .stepL ⟨rfl, u, u, hs, .fence _ _ empty, .refl⟩ (.stepL rfl .refl)⟩

end Silmaril.Machine.MemInterface.V2.Sail.ByteWhile
