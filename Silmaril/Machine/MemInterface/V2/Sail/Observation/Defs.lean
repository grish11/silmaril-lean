module

public import Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Thms

/-!
# Sets of WHILE outcomes

Fix a backend, variable layout, initial memory and view. Both `handler` and
`machine` then have type `PProgram ι UInt8 K → Set O`. This is the model
type for program comparisons at a fixed signature. Use `sequential` to
restrict either model along the shared sequential inclusion.

A finite view can observe the full schedule or project it with
`Visible.events`. Use `.complete` to require skip. For drained TSO outcomes
also filter on `∀ t, s.buffer t = []` at the endpoint. A prefix can end
anywhere, including at the initial state. An infinite view receives one
coherent schedule and state stream. It can include silent divergence.
No fairness, progress, implicit initialization or drainage is assumed.

Only successful ordinary accesses and MFENCE have machine observations.
Expressions are evaluated left to right, one request per scheduling point.
Thread paths persist, and fork and join do not imply fences.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Observation

open Silmaril.Semantics.While (Program PProgram)
open Cslib (LTS ωSequence)
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

universe u
variable {K S ι : Type} {O : Type u}

abbrev Tick := Control.Tick Thread (XEvent Thread)
abbrev Code (K : Type) := While.Code (interface (x86BaseConfig.withBarrier K))

/-- Three independently usable transition systems, with a checked bridge. -/
structure Backend (K S : Type) where
  run : LTS (Code K × S) Tick
  control : LTS (Code K) Tick
  memory : LTS S Tick
  factors : Control.Factors run control memory

def sc : Backend X86FenceKind Mem where
  run := (While.program x86Interface).run Control.sc Control.noEnv
  control := (While.program x86Interface).schedule
  memory := Control.memory SCStep Control.noEnv
  factors := Control.sc_factors (While.program x86Interface)

def tso : Backend X86FenceKind (XState Thread) where
  run := (While.program x86Interface).run Control.tso XFlush
  control := (While.program x86Interface).schedule
  memory := Control.memory XWeakStep XFlush
  factors := Control.tso_factors (While.program x86Interface)

/-- Restrict the actual handler. Control still stores the unfenced residual. -/
def noFenceSC : Backend PEmpty Mem where
  run := (While.program noFenceInterface).run (Control.restrict noFenceToX86 Control.sc) Control.noEnv
  control := ((While.program noFenceInterface).map noFenceToX86).schedule
  memory := Control.memory SCStep Control.noEnv
  factors := Control.noFence_sc (While.program noFenceInterface)

def noFenceTSO : Backend PEmpty (XState Thread) where
  run := (While.program noFenceInterface).run (Control.restrict noFenceToX86 Control.tso) XFlush
  control := ((While.program noFenceInterface).map noFenceToX86).schedule
  memory := Control.memory XWeakStep XFlush
  factors := Control.noFence_tso (While.program noFenceInterface)

/-- A filter and projection on witnesses of the chosen execution regime. -/
inductive View (K S : Type) (O : Type u) where
  | finitePrefix (keep : List Tick → Code K × S → Prop)
      (project : List Tick → Code K × S → O)
  | complete (keep : List Tick → S → Prop) (project : List Tick → S → O)
  | infinite (keep : ωSequence Tick → ωSequence (Code K × S) → Prop)
      (project : ωSequence Tick → ωSequence (Code K × S) → O)

/-- Complete executions observed through the visible instruction word. -/
def View.instructions (keep : List (XEvent Thread) → S → Prop)
    (project : List (XEvent Thread) → S → O) : View K S O :=
  .complete (fun zs => keep (Visible.events zs)) (fun zs => project (Visible.events zs))

/-- Common observation of the two semantics. The filter and projection
always apply to the same witness, including its initialization. -/
def View.outcomes (v : View K S O) (start : Code K × S)
    (finiteRun : List Tick → Code K × S → Prop)
    (omegaRun : ωSequence (Code K × S) → ωSequence Tick → Prop) : Set O :=
  match v with
  | .finitePrefix keep project =>
    {o | ∃ zs x, finiteRun zs x ∧ keep zs x ∧ project zs x = o}
  | .complete keep project =>
    {o | ∃ zs s, finiteRun zs (.skip, s) ∧ keep zs s ∧ project zs s = o}
  | .infinite keep project =>
    {o | ∃ zs xs, xs 0 = start ∧ omegaRun xs zs ∧ keep zs xs ∧ project zs xs = o}

/-- Run the Sail handler against the lowered shared WHILE tree. -/
def handler (b : Backend K S) (addr : ι → BitVec 64) (initial : S) (v : View K S O) :
    PProgram ι UInt8 K → Set O := fun p =>
  let start := (ByteWhile.parallel (ByteWhile.x86 addr) p, initial)
  v.outcomes start (b.run.MTr start) b.run.OmegaExecution

/-- Guess replies in the control language and check the same schedule
against the independent memory machine. -/
def machine (b : Backend K S) (addr : ι → BitVec 64) (initial : S) (v : View K S O) :
    PProgram ι UInt8 K → Set O := fun p =>
  let code := ByteWhile.parallel (ByteWhile.x86 addr) p
  v.outcomes (code, initial)
    (fun zs x => b.control.MTr code zs x.1 ∧ b.memory.MTr initial zs x.2)
    (fun xs zs => b.control.OmegaExecution (xs.map Prod.fst) zs ∧
      b.memory.OmegaExecution (xs.map Prod.snd) zs)

/-- Embed the no-fence language via the initial fence-kind arrow. -/
def includeNoFence (p : PProgram ι UInt8 PEmpty) : PProgram ι UInt8 X86FenceKind :=
  p.map (Silmaril.Semantics.While.Atom.map id noFenceToX86FenceKind.fn) id

def sequential (model : PProgram ι UInt8 K → Set O) : Program ι UInt8 K → Set O :=
  fun p => model p.toPar

end Silmaril.Machine.MemInterface.V2.Sail.Observation
