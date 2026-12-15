module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Memory

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open Control V2.X86 Silmaril.X86.MemoryModel.Tso

variable {A : Interface.{0, 0}} {T Q F : Type} [DecidableEq T] {M : Profile A T F}
    {b : RaceLadder.Model} {sync : Edges T F} {p : RaceUB.Policy}
    {P : Program x86Interface T Q} {q q' : Q} {m u : Mem} {es : List (XEvent T)}

/-- Offers after arbitrary reachable prefixes agree, even before TSO drainage. -/
theorem memory_fault (maps : MemoryMaps M b) :
    Fault M sync p (P.map (Extension.inl x86Interface A)) q m ↔ RaceLadder.Fault b p P q m :=
  Proofs.memory_fault maps

/-- Restrict the control vocabulary and compare observations in the original alphabet. -/
theorem memory_checked (maps : MemoryMaps M b) :
    Checked M sync p (P.map (Extension.inl x86Interface A)) q q' m (es.map Sum.inl) u ↔
      RaceLadder.Checked b p P q q' m es u :=
  Proofs.memory_checked maps

/-- For plain conflict UB the three underlying memory models coincide on this image. -/
theorem memory_conflict (maps : MemoryMaps M b) :
    Checked M sync .conflict (P.map (Extension.inl x86Interface A)) q q' m
      (es.map Sum.inl) u ↔ RaceUB.Runs .conflict P q q' m es u :=
  (memory_checked maps).trans RaceLadder.checked_conflict_iff

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
