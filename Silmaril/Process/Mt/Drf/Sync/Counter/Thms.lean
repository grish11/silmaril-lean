module

public import Silmaril.Process.Mt.Drf.Sync.Counter.Defs
import Silmaril.Proofs.Process.Mt.Drf.Sync.Counter

/-!
# Countermodels to `Task.drfSc`: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Sync/Counter.lean`), for
both variants `v` of the store-buffering process of `Drf/Sync/Counter/Defs`:

* `cx_evLocal`: plain steps have exact access lists (`EvLocal`);
* `cx_raceFree`: the process is race-free under SC (`RaceFree`);
* **`cx_tso`**: a TSO run from the start ends, with every buffer drained, with thread `1` at
  pc `2` and thread `2` at pc `1`;
* **`cx_not_sc`**: no SC run reaches such a configuration;
* **`not_drfSc`**: `Drf/Proc`'s `Task.drfSc` is false;
* `drfSc_needs_syncLocal`: the `fetch` variant has honest primitive footprints (`PrimFp`) and
  is still a counterexample; it fails `SyncLocal` (`cxFetch_not_syncLocal`);
* `drfSc_needs_primFp`: the `fp` variant has local synchronising control (`SyncLocal`) and is
  still a counterexample; it fails `PrimFp` (`cxFp_not_primFp`).

So `Drf/Sync`'s corrected `Task.drfScSync` drops neither premise.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Sync.Counter

open Silmaril.Process.Mt

theorem cx_evLocal (v : Bool) : EvLocal (cx v) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_evLocal v

theorem cx_raceFree (v : Bool) : RaceFree (cx v) (cxP v) (Base.none Unit) cxC0 :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_raceFree v

/-- **A drained TSO endpoint** in which each thread missed the other's write. -/
theorem cx_tso (v : Bool) : ∃ c, MtReach (cx v) tso (cxP v) (Base.none Unit) cxC0.toTso c ∧
    c.Drained ∧ c.th 1 = some { st := .run (2 : Nat) } ∧ c.th 2 = some { st := .run (1 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_tso v

/-- **No SC run** has both threads miss the other's write. -/
theorem cx_not_sc (v : Bool) : ¬ ∃ C, MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 C ∧
    C.th 1 = some { st := .run (2 : Nat) } ∧ C.th 2 = some { st := .run (1 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_not_sc v

theorem cxFetch_primFp : PrimFp (cxP false) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFetch_primFp

theorem cxFetch_not_syncLocal : ¬ SyncLocal (cx false) (cxP false) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFetch_not_syncLocal

theorem cxFp_syncLocal : SyncLocal (cx true) (cxP true) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFp_syncLocal

theorem cxFp_not_primFp : ¬ PrimFp (cxP true) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFp_not_primFp

/-- Variant `v` is a counterexample to the conclusion of `Task.drfSc`. -/
theorem cx_counter (v : Bool) : ∃ c, MtReach (cx v) tso (cxP v) (Base.none Unit) cxC0.toTso c ∧
    c.Drained ∧ ¬ MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 c.ofTso :=
  let ⟨c, hc, hd, h1, h2⟩ := cx_tso v; ⟨c, hc, hd, fun h => cx_not_sc v ⟨_, h, h1, h2⟩⟩

/-- **`Task.drfSc` is false.** -/
theorem not_drfSc : ¬ Task.drfSc := fun h =>
  let ⟨c, hc, hd, hn⟩ := cx_counter false
  hn (h (cx false) (cxP false) (Base.none Unit) cxC0 c (cx_evLocal false) (cx_raceFree false) hc hd)

/-- **Honest primitive footprints do not repair `Task.drfSc`**: without `SyncLocal`, an
`EvLocal`, `PrimFp`, race-free process has a drained TSO endpoint SC does not reach. -/
theorem drfSc_needs_syncLocal : EvLocal (cx false) ∧ PrimFp (cxP false) ∧
    RaceFree (cx false) (cxP false) (Base.none Unit) cxC0 ∧
    ∃ c, MtReach (cx false) tso (cxP false) (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach (cx false) sc (cxP false) (Base.none Unit) cxC0 c.ofTso :=
  ⟨cx_evLocal false, cxFetch_primFp, cx_raceFree false, cx_counter false⟩

/-- **Local synchronising control does not repair `Task.drfSc`**: without `PrimFp`, an
`EvLocal`, `SyncLocal`, race-free process has a drained TSO endpoint SC does not reach. -/
theorem drfSc_needs_primFp : EvLocal (cx true) ∧ SyncLocal (cx true) (cxP true) ∧
    RaceFree (cx true) (cxP true) (Base.none Unit) cxC0 ∧
    ∃ c, MtReach (cx true) tso (cxP true) (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach (cx true) sc (cxP true) (Base.none Unit) cxC0 c.ofTso :=
  ⟨cx_evLocal true, cxFp_syncLocal, cx_raceFree true, cx_counter true⟩

end Silmaril.Process.Mt.Sync.Counter
