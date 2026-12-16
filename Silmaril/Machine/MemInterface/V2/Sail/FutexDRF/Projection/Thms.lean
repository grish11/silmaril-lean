module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Protected

/-! # Project mixed data and futex-lock executions to Sail mutex executions -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection

open Silmaril.X86.MemoryModel.Tso
open ExtensionRace.Mutex (profile ProtectedOffers)
open ExtensionRace.WithFutex (Checked)
open AtomicWord.WithFutex (PC Extra)

variable {T Q : Type} [DecidableEq T] {a : Futex.Addr} {pc : Q → PC}
    {P : Control.Program AtomicWord.WithFutex.interface T Q} {q q' : T → Q} {m u : Mem}
    {b c : RaceLadder.Model} {p : RaceUB.Policy} {es : List (XEvent T ⊕ Extra T)}

/-- The abstract client meets the mutex discipline even on its additional
schedules, where a reply to a hidden operation need not be feasible. -/
theorem protected_offers (ok : Discipline a pc P) (start : Unheld pc q) :
    ProtectedOffers .sc (mutexClient a pc P).interleave q m :=
  Proofs.protected_offers ok start

/-- The abstract SC execution retains the exact local control endpoints
and matches the holder to the actual abstract mutex owner. -/
theorem to_mutex (ok : Discipline a pc P) (start : Unheld pc q)
    (h : Checked b p P.interleave q q' m es u) :
    ∃ l : Mutex.Locks T Unit,
      Visible.Runs (ExtensionRace.run (profile T .sc) (mutexClient a pc P).interleave)
        (q, Mutex.scInitial (payload a m)) (es.filterMap emit) (q', payload a u, l) ∧
      (∀ t, pc (q' t) = .held ↔ l.owner a.val = some t) :=
  Proofs.to_mutex ok start h

/-- Any of the six checked concrete interpretations refines the
defined mutex observations on any of the three machines. -/
theorem refines (ok : Discipline a pc P) (start : Unheld pc q)
    (h : Checked b p P.interleave q q' m es u) :
    ExtensionRace.Runs (profile T c) (mutexClient a pc P).interleave q q'
      (payload a m) (es.filterMap emit) (payload a u) :=
  Proofs.refines ok start h

/-- Loads of this payload byte return the last preceding store or the
initial byte. Its absence disables the load until a store covers it. -/
theorem publication (ok : Discipline a pc P) (start : Unheld pc q)
    (h : Checked b p P.interleave q q' m es u) {i : Nat} (outside : ¬ RA.InSpan a.val 4 i) :
    Execution (Mutex.ByteStep i) (m i) (es.filterMap emit) (u i) :=
  Proofs.publication ok start h outside

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection
