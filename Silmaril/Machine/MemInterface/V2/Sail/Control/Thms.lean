module

public import Silmaril.Machine.MemInterface.V2.Sail.Control.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Control.Correspondence

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Control

open Cslib
open Silmaril.X86.MemoryModel.Tso
open V2.X86 V2.X86.Bridge

variable {I J : Interface.{0, 0}} {T Q S E : Type}

/-- Equality of transition systems transports every finite or infinite execution
and any predicate on the endpoints. Replies need not be mapped injectively. -/
theorem Program.run_map (P : Program I T Q) (f : Interface.Hom I J)
    (H : Handler J T E S) (env : S → S → Prop) :
    (P.map f).run H env = P.run (restrict f H) env :=
  Proofs.Program.run_map P f H env

/-- Adapt each thread separately or adapt the scheduled program as a whole. -/
theorem Program.interleave_map (P : Program I T Q) (f : Interface.Hom I J) :
    (P.map f).interleave = P.interleave.map f :=
  Proofs.Program.interleave_map P f

/-- Soundness and completeness with the same schedule and both endpoints. -/
theorem Factors.finite {L : LTS (Q × S) E} {C : LTS Q E} {M : LTS S E}
    (h : Factors L C M) (x : Q × S) (zs : List E) (y : Q × S) :
    L.MTr x zs y ↔ C.MTr x.1 zs y.1 ∧ M.MTr x.2 zs y.2 :=
  Proofs.Factors.finite h x zs y

/-- Infinite execution uses one coherent state stream, including silent ticks. -/
theorem Factors.infinite {L : LTS (Q × S) E} {C : LTS Q E} {M : LTS S E}
    (h : Factors L C M) (xs : ωSequence (Q × S)) (zs : ωSequence E) :
    L.OmegaExecution xs zs ↔
      C.OmegaExecution (xs.map Prod.fst) zs ∧ M.OmegaExecution (xs.map Prod.snd) zs :=
  Proofs.Factors.infinite h xs zs

/-- Apply `Factors.finite` or `Factors.infinite` to check any successful SC run. -/
theorem sc_factors (P : Program x86Interface T Q) :
    Factors (P.run sc noEnv) P.schedule (memory SCStep noEnv) :=
  Proofs.sc_factors P

/-- FIFO TSO, with arbitrary initial and final buffers and independent flushes. -/
theorem tso_factors [DecidableEq T] (P : Program x86Interface T Q) :
    Factors (P.run tso XFlush) P.schedule (memory XWeakStep XFlush) :=
  Proofs.tso_factors P

/-- Restrict along the image of the initial fence-kind arrow. -/
theorem noFence_sc (P : Program noFenceInterface T Q) :
    Factors (P.run (restrict noFenceToX86 sc) noEnv)
      (P.map noFenceToX86).schedule (memory SCStep noEnv) := by
  rw [← Program.run_map]
  exact sc_factors _

theorem noFence_tso [DecidableEq T] (P : Program noFenceInterface T Q) :
    Factors (P.run (restrict noFenceToX86 tso) XFlush)
      (P.map noFenceToX86).schedule (memory XWeakStep XFlush) := by
  rw [← Program.run_map]
  exact tso_factors _

end Silmaril.Machine.MemInterface.V2.Sail.Control
