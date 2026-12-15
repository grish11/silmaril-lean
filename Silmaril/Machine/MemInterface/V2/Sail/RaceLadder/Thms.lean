module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.Inclusion

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy)

variable {T Q : Type} [DecidableEq T] {P : Program x86Interface T Q}
    {q q' : Q} {m u : Mem} {es : List (XEvent T)} {b : Model} {p : Policy}

/-- Exact agreement with the existing SC interpretation of both policies. -/
theorem checked_sc_iff :
    Checked .sc p P q q' m es u ↔ RaceUB.Runs p P q q' m es u :=
  Proofs.checked_sc_iff

/-- TSO endpoints drain on the defined branch only. -/
theorem checked_tso_iff :
    Checked .tso p P q q' m es u ↔ Fault .tso p P q m ∨
      (RaceUB.clean p [] (es.map Action.mem) = true ∧ Visible.Runs P.schedule q es q' ∧
        Execution XWeakStep (xembed m) es (xembed u)) := by
  rw [Checked, Runs, Visible.tso_execution_iff _ _ _ (xembed m) _ _ (.inr fun _ => rfl)]

/-- RA observations are the first-fault interpretation of the independent view machine. -/
theorem checked_ra_iff :
    Checked .ra p P q q' m es u ↔
      RaceUB.Accepts P.schedule Action.mem p RA.Step RA.finalMem q q' (RA.initial m) es u :=
  Proofs.checked_ra_iff

/-- The bottom row preserves endpoints and the entire word. -/
theorem sc_to_tso (h : Runs .sc P q q' m es u) : Runs .tso P q q' m es u :=
  Visible.of_sc h

theorem tso_to_ra (h : Runs .tso P q q' m es u) : Runs .ra P q q' m es u :=
  RA.of_tso h (fun _ => rfl)

/-- Vertical arrows, including all three write/write UB interpretations. -/
theorem base_to_checked (h : Runs b P q q' m es u) : Checked b p P q q' m es u :=
  Proofs.base_to_checked h

theorem checked_iff_of_no_fault (safe : ¬ Fault b p P q m) :
    Checked b p P q q' m es u ↔ Runs b P q q' m es u :=
  ⟨fun h => (h.resolve_left safe).2, base_to_checked⟩

/-- The same racing request is reachable under TSO. -/
theorem fault_sc_to_tso (h : Fault .sc p P q m) : Fault .tso p P q m :=
  Proofs.fault_sc_to_tso h

/-- Even a prefix with undrained buffers has an RA replay up to the offer. -/
theorem fault_tso_to_ra (h : Fault .tso p P q m) : Fault .ra p P q m :=
  Proofs.fault_tso_to_ra h

/-- Horizontal arrows for a fixed policy. Take `.writesOnly` for the upper row. -/
theorem checked_sc_to_tso (h : Checked .sc p P q q' m es u) : Checked .tso p P q q' m es u :=
  h.imp fault_sc_to_tso (fun ⟨ok, run⟩ => ⟨ok, sc_to_tso run⟩)

theorem checked_tso_to_ra (h : Checked .tso p P q q' m es u) : Checked .ra p P q q' m es u :=
  h.imp fault_tso_to_ra (fun ⟨ok, run⟩ => ⟨ok, tso_to_ra run⟩)

omit [DecidableEq T] in
/-- The endpoint may be filtered and the word and heap hidden after comparison. -/
theorem outcomes_mono {O : Type _} {done : Q → Prop}
    {project : Q → List (XEvent T) → Mem → O}
    {R S : Q → Mem → List (XEvent T) → Mem → Prop}
    (incl : ∀ {a xs v}, R a m xs v → S a m xs v) :
    outcomes m done project R ⊆ outcomes m done project S := by
  rintro _ ⟨a, xs, v, h, hd, ho⟩
  exact ⟨a, xs, v, incl h, hd, ho⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder
