module

public import Silmaril.Machine.MemInterface.V2.Sail.Observation.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Observation.Proofs

open Silmaril.Semantics.While (PProgram)
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

universe u
variable {K S ι : Type} {O : Type u}

/-- Equality of models for every filter and projection, in all three regimes.
Specialize to `sc`, `tso`, `noFenceSC` or `noFenceTSO`. -/
theorem handler_eq_machine (b : Backend K S) (addr : ι → BitVec 64)
    (initial : S) (v : View K S O) :
    handler b addr initial v = machine b addr initial v := by
  funext p
  unfold handler machine
  dsimp only
  congr 1
  · funext zs x
    exact propext (b.factors.finite ..)
  · funext xs zs
    exact propext (b.factors.infinite xs zs)

/-- The same model equality for sequential syntax. -/
theorem sequential_eq (b : Backend K S) (addr : ι → BitVec 64)
    (initial : S) (v : View K S O) :
    sequential (handler b addr initial v) = sequential (machine b addr initial v) := by
  rw [handler_eq_machine]

/-- Membership via a visible word. Apply `Visible.sc_iff` or `Visible.tso_iff`
to the run to use the machine's original instruction execution. -/
theorem mem_instructions (b : Backend K S) (addr : ι → BitVec 64) (initial : S)
    (keep : List (XEvent Thread) → S → Prop) (project : List (XEvent Thread) → S → O)
    (p : PProgram ι UInt8 K) (o : O) :
    o ∈ handler b addr initial (.instructions keep project) p ↔
      ∃ es s, Visible.Runs b.run (ByteWhile.parallel (ByteWhile.x86 addr) p, initial)
        es (.skip, s) ∧ keep es s ∧ project es s = o := by
  constructor
  · rintro ⟨zs, s, run, accepted, eq⟩
    exact ⟨Visible.events zs, s, ⟨zs, run, rfl⟩, accepted, eq⟩
  · rintro ⟨es, s, ⟨zs, run, rfl⟩, accepted, eq⟩
    exact ⟨zs, s, run, accepted, eq⟩

/-- For complete outcomes, even the model on the full x86 grammar restricts
along the syntax inclusion. No observation of a residual tree is needed. -/
theorem noFenceSC_complete (addr : ι → BitVec 64) (initial : Mem)
    (keep : List Tick → Mem → Prop) (project : List Tick → Mem → O) :
    handler noFenceSC addr initial (.complete keep project) =
      machine sc addr initial (.complete keep project) ∘ includeNoFence := by
  rw [← handler_eq_machine]
  funext p
  exact Set.ext fun _ => exists_congr fun zs => exists_congr fun s =>
    and_congr_left fun _ => ByteWhile.noFence_complete addr p Control.sc Control.noEnv initial zs s

theorem noFenceTSO_complete (addr : ι → BitVec 64) (initial : XState Thread)
    (keep : List Tick → XState Thread → Prop) (project : List Tick → XState Thread → O) :
    handler noFenceTSO addr initial (.complete keep project) =
      machine tso addr initial (.complete keep project) ∘ includeNoFence := by
  rw [← handler_eq_machine]
  funext p
  exact Set.ext fun _ => exists_congr fun zs => exists_congr fun s =>
    and_congr_left fun _ => ByteWhile.noFence_complete addr p Control.tso XFlush initial zs s

end Silmaril.Machine.MemInterface.V2.Sail.Observation.Proofs
