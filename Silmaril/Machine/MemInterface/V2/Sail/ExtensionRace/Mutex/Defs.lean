module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

/-! # Race policies for the Sail mutex handlers -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex

open Sail.Mutex

/-- Untouched ownership and publication semantics. The gate is always open. -/
def profile (T : Type) [DecidableEq T] : RaceLadder.Model → Profile api T (Event T)
  | .sc => ⟨sc, scInitial, scFinal, enabled, fun h => ⟨h.1.1, trivial⟩⟩
  | .tso => ⟨tso, tsoInitial, tsoFinal, enabled, fun h => ⟨h.1.1, trivial⟩⟩
  | .ra => ⟨ra, raInitial, raFinal, enabled, fun h => ⟨h.1.1, trivial⟩⟩

variable {T : Type} [DecidableEq T]

/-- Initialize all locks free and their publication views to zero. -/
def maps (b : RaceLadder.Model) : MemoryMaps (profile T b) b :=
  match b with
  | .sc => ⟨Extension.frameLift (core .sc) (free ()), Extension.frameProj (core .sc) _,
      fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ h => h, fun _ _ h => h⟩
  | .tso => ⟨Extension.frameLift (core .tso) (free ()), Extension.frameProj (core .tso) _,
      fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ h => h, fun _ _ h => h⟩
  | .ra => ⟨Extension.frameLift (core .ra) (free (fun _ _ => 0)), Extension.frameProj (core .ra) _,
      fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ h => h, fun _ _ h => h⟩

/-- The full observation includes successful mutex calls. -/
abbrev Checked {Q : Type} (b : RaceLadder.Model) (p : RaceUB.Policy)
    (P : Control.Program Sail.Mutex.interface T Q) :=
  ExtensionRace.Checked (profile T b) sync p P

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex
