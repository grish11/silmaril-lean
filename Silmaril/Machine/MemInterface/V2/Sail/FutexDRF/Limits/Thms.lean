module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Issue
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Alias

/-! # Partial byte memory, errors, and necessary guards in the mixed ladder -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits

open V2.X86 Silmaril.X86.MemoryModel.Tso
open ExtensionRace (run Runs Fault actions)
open ExtensionRace.WithFutex (profile sync Checked Separated)
open AtomicWord.WithFutex (Extra)
open Handoff (start key)

variable {T Q : Type} {m u : Mem} {i : Nat}
    {b : RaceLadder.Model} {p : RaceUB.Policy}

/-- The raw SC bridge returns an error on a hole. No extension race
profile has an observable ordinary event for that reply. -/
theorem raw_abort {n : Nat} (req : MemRequest n 0 64 Unit X86AccessDescriptor) (t : T)
    (ok : req.accessKind.isStandalone = true) (hole : m i = none) (hit : RA.InSpan req.address.toNat n i) :
    Bridge.scHandler t (.read n 0 req) m (.error ()) m :=
  (Bridge.scHandler_read_abort t n req ok m m).mpr ⟨rfl, Proofs.missing hole hit⟩

theorem no_error {A : Interface.{0, 0}} {F : Type} {M : ExtensionRace.Profile A T F}
    {n : Nat} {req : MemRequest n 0 64 Unit X86AccessDescriptor} {t e s v} :
    ¬ M.model.base.handle t (.read n 0 req) (.error ()) e s v :=
  Proofs.no_error

section Bytes

variable [DecidableEq T] {P : Control.Program AtomicWord.WithFutex.interface T Q}
    {q q' : Q} {s : (profile T b).model.base.State} {es : List (XEvent T ⊕ Extra T)}

/-- An untouched hole cannot supply an ordinary load, atomic operation
or wait comparison. It remains a hole in any observable final heap. -/
theorem unmapped (hole : m i = none) (miss : ∀ e ∈ es, ¬ supplies i e)
    (path : Visible.Runs (run (profile T b) P) (q, (profile T b).initial m) es (q', s)) :
    (∀ e ∈ es, ¬ needs i e) ∧ (∀ u, (profile T b).final s u → u i = none) :=
  Proofs.unmapped hole miss path

/-- A strictly earlier ordinary store is necessary. No reservation,
race check, drainage or assumptions on control are needed for this fact. -/
theorem earlier_store {pre post : List (XEvent T ⊕ Extra T)} {e : XEvent T ⊕ Extra T}
    (path : Visible.Runs (run (profile T b) P)
      (q, (profile T b).initial m) (pre ++ e :: post) (q', s)) (hole : m i = none) (need : needs i e) :
    ∃ f ∈ pre, supplies i f :=
  Proofs.earlier_store path hole need

end Bytes

/-! ## A plain load aliases the atomic word -/

variable {q : Nat}

/-- Only one thread issues ordinary requests. This monitor checks
plain data pairs, so it cannot report the mixing of access kinds. -/
theorem alias_safe : ¬ Fault (profile Bool b) sync p aliasClient q m :=
  Proofs.alias_safe

/-- RA permits a stale byte read after a successful CAS. Even SC with
full conflict UB cannot match it at any final heap. -/
theorem alias_gap (p : RaceUB.Policy) :
    Checked .ra p aliasClient 0 2 start stale (AtomicWord.put start key 1) ∧
      ∀ u, ¬ Checked .sc .conflict aliasClient 0 2 start stale u :=
  Proofs.alias_gap p

/-- This word meets the forward TSO-to-RA guard on ordinary stores. -/
theorem alias_allowed : ∀ e ∈ stale, ExtensionSimulation.WithFutex.Allowed (· = key) e := by
  simp only [stale, List.forall_mem_cons]
  exact ⟨rfl, trivial, by simp⟩

/-- No choice of reserved addresses meets the two-way comparison's guard. -/
theorem alias_not_separated (words : Futex.Addr → Prop) : ¬ Separated words aliasClient :=
  fun h => (alias_gap .conflict).2 _
    (ExtensionRace.WithFutex.ra_to_conflict h (alias_gap .conflict).1)

/-! ## A racing offer without any feasible reply -/

variable {accept : Bool} {es : List (XEvent Bool ⊕ Extra Bool)}

/-- All actual prefixes are conflict-clean and identical in the two
graphs. Neither graph can pass the read to reach control state 3. -/
theorem actual {s} (h : Visible.Runs (run (profile Bool b) (holeClient accept))
    (0, (profile Bool b).initial start) es (q, s)) :
    q ≤ 2 ∧ RaceUB.clean .conflict [] (actions sync es) = true ∧
      ∀ other, Visible.Runs (run (profile Bool b) (holeClient other))
        (0, (profile Bool b).initial start) es (q, s) :=
  Proofs.actual h

/-- Full conflict UB arises from the infeasible successful read offer.
An error-only offer and the writes-only policy both avoid the fault. -/
theorem issue_iff :
    Fault (profile Bool b) sync p (holeClient accept) 0 start ↔ accept = true ∧ p = .conflict :=
  Proofs.issue_iff

/-- Exact program behaviors, for both controls and all six interpretations. -/
theorem hole_checked_iff :
    Checked b p (holeClient accept) 0 q start es u ↔
      (accept = true ∧ p = .conflict) ∨ Runs (profile Bool .sc) (holeClient false) 0 q start es u :=
  Proofs.hole_checked_iff

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits
