module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Reservation

/-! Match the complete prefixes used to detect a first conflict, including readiness. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs

open Silmaril.X86.MemoryModel.Tso
open ExtensionRace (Replay)

variable {T Q : Type} [DecidableEq T] {q : Q} {m : Mem} {p : RaceUB.Policy}
    {words : Sail.Futex.Addr → Prop}

open ExtensionRace.Mutex in
theorem mutex_replay {P : Control.Program Sail.Mutex.interface T Q} :
    Replay (profile T .tso) (profile T .ra) Sail.Mutex.sync p P q m := by
  intro es a s h _
  rw [run_eq] at h
  obtain ⟨v, path, _, finish⟩ := Mutex.tso_ra h
  rw [run_eq]
  exact ⟨v, path, fun _ _ => trivial, finish⟩

open ExtensionRace.Futex in
theorem wait_replay {P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q}
    (sep : Futex.Reserved words P) :
    Replay (profile T .tso) (profile T .ra) sync p P q m := by
  intro es a s h _
  rw [run_tso] at h
  obtain ⟨v, path, slots, finish⟩ := Futex.tso_ra h (Futex.reserved_events sep h)
  rw [run_ra]
  exact ⟨v, path, fun t ready => (congrFun slots t).symm.trans ready, finish⟩

open ExtensionRace.Futex in
theorem sc_wait_replay {P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q} :
    Replay (profile T .sc) (profile T .ra) sync p P q m := by
  intro es a s h _
  rw [run_sc] at h
  obtain ⟨v, path, slots, finish⟩ := Futex.sc_ra h
  rw [run_ra]
  exact ⟨v, path, fun t ready => (congrFun slots t).symm.trans ready,
    fun _ eq => Eq.trans finish eq⟩

open ExtensionRace.AtomicWord in
theorem atomic_replay {P : Control.Program Sail.AtomicWord.iface T Q} (sep : Separated words P) :
    Replay (profile T .tso) (profile T .ra) sync p P q m := by
  intro es a s h _
  have ok := atomic_events sep h
  rw [run_eq] at h
  obtain ⟨v, path, finish⟩ := AtomicWord.tso_ra h ok
  rw [run_eq]
  refine ⟨v, path, fun _ _ => trivial, fun u eq => ?_⟩
  change s = xembed u at eq
  rw [eq] at finish
  exact finish (fun _ => rfl)

open ExtensionRace.WithFutex in
theorem joint_replay {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    (sep : Separated words P) : Replay (profile T .tso) (profile T .ra) sync p P q m := by
  intro es a s h _
  have ok := joint_events sep h
  rw [run_tso] at h
  obtain ⟨v, path, slots, finish⟩ := WithFutex.tso_ra h ok
  rw [run_ra]
  exact ⟨v, path, fun t ready => (congrFun slots t).symm.trans ready, finish⟩

open ExtensionRace in
theorem conflict_iff {A : Interface.{0, 0}} {F : Type} (B : RaceLadder.Model → Profile A T F)
    {b : RaceLadder.Model} {sync : Edges T F} {P : Control.Program (Extension.sum V2.X86.x86Interface A) T Q}
    {q' : Q} {es : List (XEvent T ⊕ F)} {u : Mem}
    (f : Replay (B .sc) (B .tso) sync .conflict P q m)
    (g : Replay (B .tso) (B .ra) sync .conflict P q m)
    (h : Replay (B .ra) (B .sc) sync .conflict P q m) :
    Checked (B b) sync .conflict P q q' m es u ↔ Checked (B .sc) sync .conflict P q q' m es u := by
  cases b with
  | sc => rfl
  | tso => exact ⟨checked_mono (g.trans h), checked_mono f⟩
  | ra => exact ⟨checked_mono h, checked_mono (f.trans g)⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs
