module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Defs

/-! # Boundaries of the mixed Sail behavior and race ladders -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits

open V2.X86 Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (Extra)
open Handoff (key)

/-- The only effects that can map an initially absent byte. -/
def supplies {T : Type} (i : Nat) : XEvent T ⊕ Extra T → Prop
  | .inl (.store _ a bs) => RA.InSpan a bs.length i
  | _ => False

/-- A successful ordinary load, atomic operation (including failed
CAS), or wait comparison requires all its source bytes. -/
def needs {T : Type} (i : Nat) : XEvent T ⊕ Extra T → Prop
  | .inl (.load _ a bs) => RA.InSpan a bs.length i
  | .inr (.inl e) => RA.InSpan e.cmd.addr.val 4 i
  | .inr (.inr (.wait _ a ..)) => RA.InSpan a.val 4 i
  | _ => False

/-- One CAS followed by a different thread's ordinary read of the low
byte of the very same word. There is no plain store. -/
inductive Alias : Nat → Bool → (c : AtomicWord.WithFutex.interface.Cmd) →
    AtomicWord.WithFutex.interface.Reply c → Nat → Prop
  | fast : Alias 0 false (.inr (.inl (AtomicWord.fast key))) (0 : Futex.Word) 1
  | read (r) : Alias 1 true (.inl (.read 1 0 ⟨readAcc, 4, ()⟩)) r 2

def aliasClient : Control.Program AtomicWord.WithFutex.interface Bool Nat :=
  ⟨fun _ _ _ => False, Alias⟩

def stale : List (XEvent Bool ⊕ Extra Bool) :=
  [.inr (.inl ⟨false, AtomicWord.fast key, 0⟩), .inl (.load true 4 [0])]

/-- A second thread bypasses the lock. The read overlaps a store at
byte 0, but byte 1 is absent. Both graphs accept a raw error. The flag
controls whether a successful reply is also offered. -/
inductive Hole (accept : Bool) : Nat → Bool → (c : AtomicWord.WithFutex.interface.Cmd) →
    AtomicWord.WithFutex.interface.Reply c → Nat → Prop
  | fast : Hole accept 0 false (.inr (.inl (AtomicWord.fast key))) (0 : Futex.Word) 1
  | write : Hole accept 1 false (.inl (.write 1 0 ⟨writeAcc, 0, ()⟩ (fun _ => 1) Fin.elim0)) (.ok ()) 2
  | read (r) (allowed : accept = true ∨ r = .error ()) :
      Hole accept 2 true (.inl (.read 2 0 ⟨readAcc, 0, ()⟩)) r 3

def holeClient (accept : Bool) : Control.Program AtomicWord.WithFutex.interface Bool Nat :=
  ⟨fun _ _ _ => False, Hole accept⟩

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits
