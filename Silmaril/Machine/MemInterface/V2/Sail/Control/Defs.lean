module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Defs

/-!
# Scheduling Sail memory requests

Control can hold residual code and locals. A thread can take a private step
or continue with the reply to one request. Cycles model repeated control
steps. A finite prefix need not finish and an infinite schedule need not be
fair. The caller supplies initial states and a completion predicate on control.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Control

open Cslib
open Silmaril.X86.MemoryModel.Tso
open V2.X86 V2.X86.Bridge

variable {I J : Interface.{0, 0}} {T Q S E : Type}

/-- A transition graph. Neither relation can inspect memory directly. -/
structure Program (I : Interface.{0, 0}) (T Q : Type) where
  silent : Q → T → Q → Prop
  issue : Q → T → (c : I.Cmd) → I.Reply c → Q → Prop

/-- At each tick at most one thread advances. The other controls stay fixed. -/
def Program.interleave (P : Program I T Q) : Program I T (T → Q) where
  silent q t q' := P.silent (q t) t (q' t) ∧ ∀ u, u ≠ t → q' u = q u
  issue q t c r q' := P.issue (q t) t c r (q' t) ∧ ∀ u, u ≠ t → q' u = q u

/-- Retain private steps and independent environment steps in the schedule. -/
inductive Tick (T E : Type) where
  | silent (thread : T)
  | effect (thread : T) (event : E)
  | env

/-- A typed relational handler with an observable event. -/
abbrev Handler (I : Interface.{0, 0}) (T E S : Type) :=
  T → (c : I.Cmd) → I.Reply c → E → S → S → Prop

/-- Schedule a control transition and answer its request in the same tick.
The environment may step independently, even after control has stopped. -/
def Program.run (P : Program I T Q) (H : Handler I T E S) (env : S → S → Prop) :
    LTS (Q × S) (Tick T E) where
  Tr x z y := match z with
    | .silent t => P.silent x.1 t y.1 ∧ x.2 = y.2
    | .effect t e => ∃ c r, P.issue x.1 t c r y.1 ∧ H t c r e x.2 y.2
    | .env => x.1 = y.1 ∧ env x.2 y.2

/-- Send commands forward and deliver adapted replies back to control. -/
def Program.map (P : Program I T Q) (f : Interface.Hom I J) : Program J T Q where
  silent := P.silent
  issue q t d v q' :=
    ∃ c, ∃ h : d = f.cmdMap c, P.issue q t c (f.replyMap c (h ▸ v)) q'

/-- Relational version of step-model restriction. Keep the target observation. -/
def restrict (f : Interface.Hom I J) (H : Handler J T E S) : Handler I T E S :=
  fun t c r e s s' => ∃ v, f.replyMap c v = r ∧ H t (f.cmdMap c) v e s s'

/-- Successful ordinary accesses of any byte count and MFENCE. Read events
carry the actual reply bytes. The adapter uses the existing bridge conversions. -/
inductive Observes (t : T) : (c : Cmd x86Config) → Reply x86Config c → XEvent T → Prop
  | load (n) (req : MemRequest n 0 64 Unit X86AccessDescriptor)
      (ok : req.accessKind.isStandalone = true) (r : ReadResult n 0) :
      Observes t (.read n 0 req) (.ok r) (.load t req.address.toNat (readResultToBytes n r))
  | store (n) (req : MemRequest n 0 64 Unit X86AccessDescriptor)
      (ok : req.accessKind.isStandalone = true) (data : Fin n → UInt8) (tags : Fin 0 → Bool) :
      Observes t (.write n 0 req data tags) (.ok ())
        (.store t req.address.toNat (dataToBytes n data))
  | fence : Observes t (.barrier .mfence) () (.fence t)

/-- Program traces, with tentative replies, generated independently of memory. -/
def Program.schedule (P : Program x86Interface T Q) : LTS Q (Tick T (XEvent T)) where
  Tr q z q' := match z with
    | .silent t => P.silent q t q'
    | .effect t e => ∃ c r, P.issue q t c r q' ∧ Observes t c r e
    | .env => q = q'

/-- Check a schedule against the memory machine alone. -/
def memory (step : S → XEvent T → S → Prop) (env : S → S → Prop) :
    LTS S (Tick T (XEvent T)) where
  Tr s z s' := match z with
    | .silent _ => s = s'
    | .effect t e => e.thread = t ∧ step s e s'
    | .env => env s s'

/-- SC admits no independent propagation. -/
def noEnv (_ _ : Mem) : Prop := False

def sc : Handler x86Interface T (XEvent T) Mem :=
  fun t c r e s s' => Observes t c r e ∧ scHandler t c s r s'

/-- Each successful command can include finite flushes before and after it.
Use XFlush as the environment relation for separate single FIFO commits. -/
def tso [DecidableEq T] : Handler x86Interface T (XEvent T) (XState T) :=
  fun t c r e s s' => Observes t c r e ∧ xTsoHandler t c s r s'

/-- Both projections see the same schedule, including control and environment ticks. -/
def Factors (L : LTS (Q × S) E) (C : LTS Q E) (M : LTS S E) : Prop :=
  ∀ x z y, L.Tr x z y ↔ C.Tr x.1 z y.1 ∧ M.Tr x.2 z y.2

end Silmaril.Machine.MemInterface.V2.Sail.Control
