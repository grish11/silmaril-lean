module

public import Silmaril.Machine.SQLite.Handle.Focus.Defs
public import Silmaril.Machine.SQLite.Handle.Thms
import Silmaril.Machine.SQLite.GlobalState.Store.Allocator.Thms

public section

namespace Silmaril.Machine.SQLite.Handle.Focus

open GlobalState

universe u

namespace Proofs

variable {Id Owner : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Other : ObjectKind → Type u} {h : HistoryOf Id Owner Other} {db stmt : Id}

private theorem distinct {i : Id} {c : Child Id Owner} {s conn}
    (parent : ConnectionAt h db s conn) (child : ChildAt h i c) : i ≠ db := by
  rintro rfl
  have clash := congrArg (fun (e : Option (HistoryEntry (Payload Id Owner Other))) =>
    (e.bind HistoryEntry.toObject).map Object.kind) (parent.symm.trans child)
  cases c <;> cases clash

theorem lifecycle {actor : Owner} {registry : List Id} {status : Status}
    (ready : MayCommand actor h db)
    (present : ChildAt h stmt (.statement ⟨db, actor⟩))
    (last : ∀ i c, ChildAt h i c → c.parent.source = db → i = stmt) :
    Step actor registry (.close .legacy (some db)) h (.status .busy) h ∧
    ∃ z done, Step actor registry (.close .deferred (some db)) h (.status .ok) z ∧
      ((observe z stmt).seek db).extract = some (.present ⟨.connection, .zombie, ⟨actor, .ready⟩⟩) ∧
      ¬ MayCommand actor z db ∧
      ((observe z db).seek stmt).extract = some (.present (Child.statement ⟨db, actor⟩).object) ∧
      MayRelease actor z (.statement ⟨db, actor⟩) ∧
      Step actor registry (.release .statement (some stmt)) z (.released status (some db)) done ∧
      (observe done db).extract = some (.freed .connection) ∧
      ((observe done db).seek stmt).extract = some (.freed .statement) := by
  have busy : Busy h db := child_blocks_source present
  let z := h.updatePresent db ready.present .zombie ⟨actor, .ready⟩
  have zombie : ConnectionAt z db .zombie ⟨actor, .ready⟩ := History.lookup_updatePresent_self ..
  have kept : ChildAt z stmt (.statement ⟨db, actor⟩) :=
    (History.lookup_updatePresent_of_ne h (distinct ready.present present) ready.present
      .zombie ⟨actor, .ready⟩).trans present
  have prior : ∀ i c, ChildAt z i c → ChildAt h i c := fun i c known =>
    (History.lookup_updatePresent_of_ne h (distinct zombie known) ready.present
      .zombie ⟨actor, .ready⟩).symm.trans known
  have allowed : MayRelease actor z (.statement ⟨db, actor⟩) := by
    refine ⟨rfl, ?_, fun _ impossible => by cases impossible⟩
    rintro ⟨i, c, known, dst⟩
    exact ready.available ⟨i, c, prior i c known, dst⟩
  obtain ⟨done, step, parentGone, stmtGone⟩ :=
    final_dependent_reaps_zombie (registry := registry) (status := status)
      kept allowed zombie (fun i c known => last i c (prior i c known))
  exact ⟨close_busy_iff.mpr ⟨rfl, busy, _, ready⟩, z, done, .closeZombie ready busy,
    zombie, zombie_no_commands zombie, kept, allowed, step, parentGone, stmtGone⟩

end Proofs
end Silmaril.Machine.SQLite.Handle.Focus
