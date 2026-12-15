module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
import Silmaril.X86.MemoryModel.Tso.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Proofs

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy clean detects record)

variable {T Q : Type} [DecidableEq T] {P : Program x86Interface T Q}
    {q q' : Q} {m u : Mem} {es : List (XEvent T)} {b : Model} {p : Policy}

theorem checked_sc_iff :
    Checked .sc p P q q' m es u ↔ RaceUB.Runs p P q q' m es u := by
  simp only [Checked, Fault, Runs, Visible.sc_iff, RaceUB.Runs, RaceUB.Accepts,
    id_eq, exists_eq_right, and_left_comm]

theorem checked_ra_iff :
    Checked .ra p P q q' m es u ↔
      RaceUB.Accepts P.schedule Action.mem p RA.Step RA.finalMem q q' (RA.initial m) es u := by
  simp only [Checked, Fault, Runs, RA.runs_iff, RaceUB.Accepts, and_left_comm]

theorem base_to_checked (h : Runs b P q q' m es u) : Checked b p P q q' m es u := by
  cases b with
  | sc =>
    obtain ⟨hc, hm⟩ := (Visible.sc_iff ..).mp h
    exact checked_sc_iff.mpr (RaceUB.accepts_of_execution id hc hm)
  | tso =>
    obtain ⟨hc, hm⟩ := (Visible.tso_execution_iff _ _ _ (xembed m) _ _ (.inr fun _ => rfl)).mp h
    rcases RaceUB.clean_or_fault (act := Action.mem) (p := p) hc hm
        (fun _ a run _ => ⟨a, run⟩) with ok | bad
    · exact .inr ⟨ok, h⟩
    · exact .inl bad
  | ra =>
    obtain ⟨hc, s, hm, rfl⟩ := (RA.runs_iff ..).mp h
    exact checked_ra_iff.mpr (RaceUB.accepts_of_execution RA.finalMem hc hm)

theorem fault_sc_to_tso (h : Fault .sc p P q m) : Fault .tso p P q m := by
  obtain ⟨pre, e, a, v, hc, hm, ok, bad⟩ := h
  exact ⟨pre, e, a, xembed v, hc, of_sc_x hm, ok, bad⟩

theorem fault_tso_to_ra (h : Fault .tso p P q m) : Fault .ra p P q m := by
  obtain ⟨pre, e, a, v, hc, hm, ok, bad⟩ := h
  obtain ⟨z, hz⟩ := RaceUB.visible_prefix hc
  have hp := (Visible.tso_execution_iff P q z (xembed m) v pre (.inr fun _ => rfl)).mpr ⟨hz, hm⟩
  obtain ⟨_, _, _, hr⟩ := RA.of_tso_prefix hp
  obtain ⟨_, w, hw, _⟩ := (RA.runs_iff ..).mp hr
  exact ⟨pre, e, a, w, hc, hw, ok, bad⟩

/-- Enlarging the detector can move the first race earlier. Only the
new detector's clean prefixes have to work on the destination machine. -/
theorem fault_replay {S V : Type} {src : S → XEvent T → S → Prop}
    {dst : V → XEvent T → V → Prop} {s : S} {v : V}
    (replay : ∀ xs a, Execution src s xs a → clean .conflict [] (xs.map Action.mem) = true →
      ∃ y, Execution dst v xs y)
    (h : RaceUB.Fault P.schedule Action.mem p src q s) :
    RaceUB.Fault P.schedule Action.mem .conflict dst q v := by
  obtain ⟨xs, e, a, z, hc, hm, _, hd⟩ := h
  obtain ⟨a', prefixCtrl⟩ := RaceUB.visible_prefix hc
  rcases RaceUB.clean_or_fault prefixCtrl hm replay with ok | earlier
  · obtain ⟨y, hy⟩ := replay xs z hm ok
    refine ⟨xs, e, a, y, hc, hy, ok, ?_⟩
    obtain ⟨pre, f, between, heq, overlap, unordered⟩ := (RaceUB.detects_iff ..).mp hd
    refine (RaceUB.detects_iff ..).mpr ⟨pre, f, between, heq, ?_, unordered⟩
    obtain ⟨hmatch, covers⟩ := (RaceUB.conflicts_iff ..).mp overlap
    refine (RaceUB.conflicts_iff ..).mpr ⟨?_, covers⟩
    cases p with
    | conflict => exact hmatch
    | writesOnly =>
      simp only [Policy.matches, Bool.and_eq_true] at hmatch
      simp [Policy.matches, hmatch.1]
  · exact earlier

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Proofs
