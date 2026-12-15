module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
public import Silmaril.Prelude.Recognizer.Thms

/-! Success profiles at a fixed consistent world. Limits remain admission
parameters. Errors and refusals are still observable in the full contracts. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

def Successes (l : Limits) (w : World) (q : Request) (v : Value) : Prop :=
  Spec l q w (.ok v)

theorem successes_functional (l : Limits) (w : World) :
    Recognizer.FunctionalOn (fun _ => True) (Successes l w) :=
  fun _ _ _ _ h k => Except.ok.inj (deterministic h k)

/-- We can relax caps and extend the facts at the same time. -/
theorem successes_mono {l k : Limits} {u w : World}
    (caps : Relaxes l k) (sub : u.has.Subset w.has) : Successes l u ≤ Successes k w :=
  fun _ _ h => spec_relax caps (success_mono sub h) (by simp)

def specProfile (l : Limits) (w : World) : Recognizer.Profile (Successes unlimited w) :=
  ⟨Successes l w, successes_mono (relaxes_unlimited l) (fun _ h => h)⟩

theorem specProfile_mono {l k : Limits} (caps : Relaxes l k) (w : World) :
    specProfile l w ≤ specProfile k w :=
  successes_mono caps (fun _ h => h)

variable {α β : Type} [Observer α] [Backend β] {b : β} {o : α} {w : World}

/-- The relation records completed successful runs. The inclusion proof
justifies comparing providers under one semantic envelope. -/
def runProfile (l : Limits) (sound : Backend.Sound b) (sub : (facts o).Subset w.has) :
    Recognizer.Profile (Successes unlimited w) :=
  ⟨fun q v => evalUsing b l q o = .ok (.ok v),
    fun q v h => (specProfile l w).property q v (evalUsing_subobserver sound sub h)⟩

theorem runProfile_le (l : Limits) (sound : Backend.Sound b) (sub : (facts o).Subset w.has) :
    runProfile l sound sub ≤ specProfile l w :=
  fun _ _ h => evalUsing_subobserver sound sub h

theorem runProfile_eq {l : Limits} (correct : Backend.Correct b l) (agree : Lawful o w) :
    runProfile l correct.sound (Facts.Equiv.subset agree) = specProfile l w :=
  Subtype.ext (funext fun q => funext fun v => propext (evalUsing_iff correct q agree (.ok v)))

/-- Checking only a projection can recover a full success when the candidate
is independently known to satisfy the uncapped specification. -/
theorem runProfile_project_iff {γ : Type} (f : Value → γ) (l : Limits)
    (sound : Backend.Sound b) (sub : (facts o).Subset w.has) {q : Request} {v : Value}
    (candidate : Spec unlimited q w (.ok v)) :
    ((runProfile l sound sub).project f).val q (f v) ↔ evalUsing b l q o = .ok (.ok v) :=
  Recognizer.Profile.project_iff_of_mem f _ (successes_functional unlimited w) trivial candidate

end Silmaril.Formats.Sqlite.Sqlar.Logical
