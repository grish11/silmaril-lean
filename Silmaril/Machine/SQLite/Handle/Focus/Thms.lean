module

public import Silmaril.Machine.SQLite.Handle.Focus.Defs
public import Silmaril.Machine.SQLite.Handle.Thms
import Silmaril.Proofs.Machine.SQLite.Handle.Focus.Laws

public section

namespace Silmaril.Machine.SQLite.Handle.Focus

open GlobalState

universe u v w t

namespace View

variable {S I : Type u} {A : Type v} {B : Type w} {C : Type t} (x : View S I A) (f : A → B)

theorem map_id : map id x = x := rfl

theorem map_comp (g : B → C) : map (g ∘ f) x = map g (map f x) := rfl

theorem extract_map : (map f x).extract = f x.extract := rfl

theorem duplicate_map : (map f x).duplicate = map (map f) x.duplicate := rfl

theorem extract_duplicate : x.duplicate.extract = x := rfl

theorem map_extract : map extract x.duplicate = x := rfl

theorem coassoc : x.duplicate.duplicate = map duplicate x.duplicate := rfl

theorem roundtrip (i : I) : (x.seek i).seek x.key = x := rfl

end View

variable {Id Owner : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Other : ObjectKind → Type u} {h : HistoryOf Id Owner Other} {db stmt : Id}

/-- Equality of the entire views includes the history, lifetime key and lookup function. -/
theorem refocus (i j : Id) :
    (observe h i).seek j = observe h j ∧
    (observe h i).duplicate.peek j = observe h j := ⟨rfl, rfl⟩

/-- Covers every present state, freed kind and absent key without collapsing cases. -/
theorem lookup_iff (i j : Id) (entry : Option (HistoryEntry (Payload Id Owner Other))) :
    ((observe h i).seek j).extract = entry ↔ h.lookup j = entry := Iff.rfl

/-- The source edge and both owners come from the same history, even for a zombie. -/
theorem related {i : Id} {c : Child Id Owner} {s conn}
    (child : ChildAt h i c) (parent : ConnectionAt h c.parent.source s conn) :
    ((observe h c.parent.source).seek i).extract = some (.present c.object) ∧
    ((observe h i).seek c.parent.source).extract = some (.present ⟨.connection, s, conn⟩) :=
  ⟨child, parent⟩

theorem commands_at (actor : Owner) (i j : Id) :
    ((observe h i).duplicate.map (fun (w : View _ _ _) => MayCommand actor w.world w.key)).peek j ↔
      MayCommand actor h j := Iff.rfl

theorem release_iff (actor : Owner) (i : Id) (c : Child Id Owner) :
    let v := (observe h c.parent.source).seek i
    ChildAt v.world v.key c ∧ MayRelease actor v.world c ↔
      ChildAt h i c ∧ MayRelease actor h c := Iff.rfl

/-- For each modeled status there is a last-statement cleanup retiring both keys. -/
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
      ((observe done db).seek stmt).extract = some (.freed .statement) :=
  Proofs.lifecycle ready present last

end Silmaril.Machine.SQLite.Handle.Focus
