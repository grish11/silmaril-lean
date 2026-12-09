module

public import Silmaril.Machine.SQLite.Spec.Shell.Defs

@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Shell

variable {Sql Cmd E : Type} (view : E → Option (Observation Sql Cmd))

theorem project_append (a b : List E) :
    project view (a ++ b) = project view a ++ project view b :=
  List.filterMap_append

theorem project_prefix {a b : List E} (h : a <+: b) :
    project view a <+: project view b := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨_, (project_append view a tail).symm⟩

theorem projectSet_mono {a b : Set (List E)} (h : a ⊆ b) :
    projectSet view a ⊆ projectSet view b :=
  fun _ ⟨log, ha, eq⟩ => ⟨log, h ha, eq⟩

/-- Safety on a projected language quantifies over *all* its concrete witnesses. -/
theorem projectSet_subset_iff (logs : Set (List E)) (safe : TraceSet Sql Cmd) :
    projectSet view logs ⊆ safe ↔ ∀ l ∈ logs, project view l ∈ safe :=
  ⟨fun h l hl => h ⟨l, hl, rfl⟩, fun h _ ⟨l, hl, eq⟩ => eq ▸ h l hl⟩

end Silmaril.Machine.SQLite.Spec.Shell
