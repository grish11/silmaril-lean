module

public import Silmaril.Machine.MemInterface.V2.Sail.Observation.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Observation.Correspondence

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Observation

open Silmaril.Semantics.While (PProgram)
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

universe u
variable {K S ι : Type} {O : Type u}

/-- Equality of models for every filter and projection, in all three regimes.
Specialize to `sc`, `tso`, `noFenceSC` or `noFenceTSO`. -/
theorem handler_eq_machine (b : Backend K S) (addr : ι → BitVec 64)
    (initial : S) (v : View K S O) :
    handler b addr initial v = machine b addr initial v :=
  Proofs.handler_eq_machine b addr initial v

/-- The same model equality for sequential syntax. -/
theorem sequential_eq (b : Backend K S) (addr : ι → BitVec 64)
    (initial : S) (v : View K S O) :
    sequential (handler b addr initial v) = sequential (machine b addr initial v) :=
  Proofs.sequential_eq b addr initial v

/-- Membership via a visible word. Apply `Visible.sc_iff` or `Visible.tso_iff`
to the run to use the machine's original instruction execution. -/
theorem mem_instructions (b : Backend K S) (addr : ι → BitVec 64) (initial : S)
    (keep : List (XEvent Thread) → S → Prop) (project : List (XEvent Thread) → S → O)
    (p : PProgram ι UInt8 K) (o : O) :
    o ∈ handler b addr initial (.instructions keep project) p ↔
      ∃ es s, Visible.Runs b.run (ByteWhile.parallel (ByteWhile.x86 addr) p, initial)
        es (.skip, s) ∧ keep es s ∧ project es s = o :=
  Proofs.mem_instructions b addr initial keep project p o

/-- For complete outcomes, even the model on the full x86 grammar restricts
along the syntax inclusion. No observation of a residual tree is needed. -/
theorem noFenceSC_complete (addr : ι → BitVec 64) (initial : Mem)
    (keep : List Tick → Mem → Prop) (project : List Tick → Mem → O) :
    handler noFenceSC addr initial (.complete keep project) =
      machine sc addr initial (.complete keep project) ∘ includeNoFence :=
  Proofs.noFenceSC_complete addr initial keep project

theorem noFenceTSO_complete (addr : ι → BitVec 64) (initial : XState Thread)
    (keep : List Tick → XState Thread → Prop) (project : List Tick → XState Thread → O) :
    handler noFenceTSO addr initial (.complete keep project) =
      machine tso addr initial (.complete keep project) ∘ includeNoFence :=
  Proofs.noFenceTSO_complete addr initial keep project

end Silmaril.Machine.MemInterface.V2.Sail.Observation
