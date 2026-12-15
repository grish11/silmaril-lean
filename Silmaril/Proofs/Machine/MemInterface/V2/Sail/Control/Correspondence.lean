module

public import Silmaril.Machine.MemInterface.V2.Sail.Control.Defs
import Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Control.Proofs

open Cslib
open Silmaril.X86.MemoryModel.Tso
open V2.X86 V2.X86.Bridge

variable {I J : Interface.{0, 0}} {T Q S E : Type}

/-- Equality of transition systems transports every finite or infinite execution
and any predicate on the endpoints. Replies need not be mapped injectively. -/
theorem Program.run_map (P : Program I T Q) (f : Interface.Hom I J)
    (H : Handler J T E S) (env : S → S → Prop) :
    (P.map f).run H env = P.run (restrict f H) env := by
  apply LTS.ext
  funext x z y
  cases z with
  | silent _ => rfl
  | env => rfl
  | effect t e =>
    apply propext
    constructor
    · rintro ⟨d, v, ⟨c, eq, hp⟩, hh⟩
      subst d
      exact ⟨c, f.replyMap c v, hp, v, rfl, hh⟩
    · rintro ⟨c, r, hp, v, rfl, hh⟩
      exact ⟨f.cmdMap c, v, ⟨c, rfl, hp⟩, hh⟩

/-- Adapt each thread separately or adapt the scheduled program as a whole. -/
theorem Program.interleave_map (P : Program I T Q) (f : Interface.Hom I J) :
    (P.map f).interleave = P.interleave.map f := by
  unfold Program.interleave Program.map
  congr 1
  funext q t d v q'
  apply propext
  exact ⟨fun ⟨⟨c, h, hp⟩, frame⟩ => ⟨c, h, hp, frame⟩,
    fun ⟨c, h, hp, frame⟩ => ⟨⟨c, h, hp⟩, frame⟩⟩

/-- Soundness and completeness with the same schedule and both endpoints. -/
theorem Factors.finite {L : LTS (Q × S) E} {C : LTS Q E} {M : LTS S E}
    (h : Factors L C M) (x : Q × S) (zs : List E) (y : Q × S) :
    L.MTr x zs y ↔ C.MTr x.1 zs y.1 ∧ M.MTr x.2 zs y.2 := by
  induction zs generalizing x with
  | nil => simp only [LTS.MTr.nil_iff, Prod.ext_iff]
  | cons z zs ih =>
    simp only [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨w, hw, hy⟩
      obtain ⟨hc, hm⟩ := (h x z w).mp hw
      obtain ⟨hc', hm'⟩ := (ih w).mp hy
      exact ⟨⟨w.1, hc, hc'⟩, ⟨w.2, hm, hm'⟩⟩
    · rintro ⟨⟨q, hc, hc'⟩, ⟨s, hm, hm'⟩⟩
      exact ⟨(q, s), (h x z (q, s)).mpr ⟨hc, hm⟩, (ih (q, s)).mpr ⟨hc', hm'⟩⟩

/-- Infinite execution uses one coherent state stream, including silent ticks. -/
theorem Factors.infinite {L : LTS (Q × S) E} {C : LTS Q E} {M : LTS S E}
    (h : Factors L C M) (xs : ωSequence (Q × S)) (zs : ωSequence E) :
    L.OmegaExecution xs zs ↔
      C.OmegaExecution (xs.map Prod.fst) zs ∧ M.OmegaExecution (xs.map Prod.snd) zs := by
  constructor
  · intro run
    exact ⟨fun i => ((h _ _ _).mp (run i)).1, fun i => ((h _ _ _).mp (run i)).2⟩
  · rintro ⟨hc, hm⟩ i
    exact (h _ _ _).mpr ⟨hc i, hm i⟩

private theorem thread_eq {t : T} {c : Cmd x86Config} {r : Reply x86Config c} {e : XEvent T}
    (h : Observes t c r e) : e.thread = t := by
  cases h <;> rfl

private theorem factors_of_bridge (P : Program x86Interface T Q)
    (H : Handler x86Interface T (XEvent T) S)
    (step : S → XEvent T → S → Prop) (env : S → S → Prop)
    (bridge : ∀ t c r e s s', H t c r e s s' ↔ Observes t c r e ∧ step s e s') :
    Factors (P.run H env) P.schedule (memory step env) := by
  intro x z y
  cases z with
  | silent _ => rfl
  | env => rfl
  | effect t e =>
    constructor
    · rintro ⟨c, r, hp, hh⟩
      obtain ⟨ho, hs⟩ := (bridge ..).mp hh
      exact ⟨⟨c, r, hp, ho⟩, thread_eq ho, hs⟩
    · rintro ⟨⟨c, r, hp, ho⟩, _, hs⟩
      exact ⟨c, r, hp, (bridge ..).mpr ⟨ho, hs⟩⟩

private theorem sc_step {t : T} {c : Cmd x86Config} {r : Reply x86Config c} {e : XEvent T}
    (h : Observes t c r e) (s s' : Mem) : scHandler t c s r s' ↔ SCStep s e s' := by
  cases h with
  | load n req ok result =>
    rw [scHandler_read_ok t n req ok]
    constructor
    · rintro ⟨rfl, hr⟩
      exact .load _ _ _ _ (by simpa only [readResultToBytes_length] using hr)
    · intro hs
      cases hs with
      | load _ _ _ hr => exact ⟨rfl, by simpa only [readResultToBytes_length] using hr⟩
  | store n req ok data tags =>
    rw [scHandler_write t n req data tags ok]
    exact ⟨fun eq => eq.symm ▸ .store .., fun hs => by cases hs; rfl⟩
  | fence => rfl

private theorem tso_step [DecidableEq T] {t : T} {c : Cmd x86Config}
    {r : Reply x86Config c} {e : XEvent T} (h : Observes t c r e) (s s' : XState T) :
    xTsoHandler t c s r s' ↔ XWeakStep s e s' := by
  cases h with
  | load n req ok result => exact xTsoHandler_read_ok t n req ok s s' result
  | store n req ok data tags => exact xTsoHandler_write t n req data tags ok s s'
  | fence => exact xTsoHandler_mfence t s s'

/-- Apply `Factors.finite` or `Factors.infinite` to check any successful SC run. -/
theorem sc_factors (P : Program x86Interface T Q) :
    Factors (P.run sc noEnv) P.schedule (memory SCStep noEnv) := by
  apply factors_of_bridge
  intro t c r e s s'
  exact ⟨fun ⟨o, h⟩ => ⟨o, (sc_step o s s').mp h⟩,
    fun ⟨o, h⟩ => ⟨o, (sc_step o s s').mpr h⟩⟩

/-- FIFO TSO, with arbitrary initial and final buffers and independent flushes. -/
theorem tso_factors [DecidableEq T] (P : Program x86Interface T Q) :
    Factors (P.run tso XFlush) P.schedule (memory XWeakStep XFlush) := by
  apply factors_of_bridge
  intro t c r e s s'
  exact ⟨fun ⟨o, h⟩ => ⟨o, (tso_step o s s').mp h⟩,
    fun ⟨o, h⟩ => ⟨o, (tso_step o s s').mpr h⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.Control.Proofs
