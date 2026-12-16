module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Boundary.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Boundary.Proofs

theorem activation_cases (b : Bool) (x : Carry model []) :
    activation model (run model (body b)) x = if b then {Sum.inr initial} else ∅ := by
  unfold activation body
  erw [run]
  cases b with
  | false =>
    change _ '' sequence ∅ _ = ∅
    simp [sequence]
  | true =>
    change _ '' sequence {(.inr (.cons ⟨1⟩ .nil, ()) : Result model [.control 2])} _ = {Sum.inr initial}
    erw [sequence_singleton, Sum.elim_inr, run, Set.image_singleton]
    rfl

theorem no_exit (b : Bool) (env : Env model []) (s : model.State) :
    run model (code b) env s = ∅ := by
  have h (x : Carry model []) (z : Result model []) :
      ¬ SSA.TypeModel.Reach (activation model (run model (body b))) x z := by
    rw [reach_iff]
    rintro ⟨last, _, exit⟩
    rw [activation_cases] at exit
    cases b <;> simp at exit
  erw [code, run]
  simp only [sequence]
  ext y
  exact ⟨fun ⟨r, hr, _⟩ => (h _ r hr).elim, fun e => e.elim⟩

theorem productive (b : Bool) :
    InfiniteTrace (backedge (activation model (run model (body b)))) initial ↔ b = true := by
  constructor
  · intro trace
    obtain ⟨next, h, _⟩ := trace.unfold
    rw [backedge, activation_cases] at h
    cases b
    · exact False.elim h
    · rfl
  · rintro rfl
    exact ⟨fun _ => initial, rfl, fun _ => by rw [backedge, activation_cases]; rfl⟩

end Silmaril.MLIRSSA.Ordered.Loops.Boundary.Proofs
