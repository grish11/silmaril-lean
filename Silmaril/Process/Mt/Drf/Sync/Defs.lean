module

public import Silmaril.Process.Mt.Drf.Proc.Defs

/-!
# DRF-SC for the process model: the corrected statement (open)

`Drf/Proc`'s `Task.drfSc` is **false** (`Drf/Sync/Counter`: `not_drfSc`). Its race notion
`Race` charges an action only with the bytes it declares (`UOut.Touches`), but nothing ties
what a thread does next to those bytes except for plain steps (`EvLocal`). Two hidden channels
break DRF-SC, each with a two-thread store-buffering countermodel:

* **synchronising control** (`SyncLocal`): whether a thread's next action is a system call,
  a primitive call or a fault, and with which arguments and continuation, may depend on bytes
  the action does not touch (on x86: the instruction fetch of a `syscall`, or of a `call` to a
  primitive). A thread then sees a byte another thread has buffered without racing on it;
* **primitive footprints** (`PrimFp`): `Race` measures a primitive call by its declared
  footprint `PrimSpec.fp` (for thread id `0`), which `MtStep` does not enforce; a
  specification that writes outside it (`PrimSpec.FpOk` fails) hides the write.

`Task.drfScSync` adds exactly these two premises. It is **open**: nothing proves it, and no
theorem assumes it. The countermodels show neither premise can be dropped
(`cxFetch_not_syncLocal`, `cxFp_not_primFp`).
-/

@[expose] public section

namespace Silmaril.Process.Mt

open Silmaril.X86.MemEvent (Agree)

variable {γ : Type}

/-- Outcomes that carry no memory and run synchronised: system calls, primitive calls, faults. -/
def UOut.Call {σ : Type} : UOut σ γ → Prop
  | .sys .. | .prim .. | .stop => True
  | _ => False

/-- **Synchronising control is local**: a system call, primitive call or fault that thread `t`
(record `r`) may perform from memory `m` it may also perform, with the same arguments and
continuations, from any memory that agrees with `m` on the bytes the action touches
(`UOut.Touches`) and has the same mapping list. Plain steps are `EvLocal`'s; library steps and
plain steps without an access list touch every byte, so the condition is vacuous for them. -/
def SyncLocal (U : UIsa γ) (P : PrimTable γ) : Prop :=
  ∀ t (r : TRec U.St) s m g (o : UOut U.St γ), U.step t s m g o → o.Call →
    ∀ n, Agree (o.Touches P r) m n → U.step t s n g o

/-- **Primitive footprints are honest**: every primitive respects its footprint
(`PrimSpec.FpOk`), and the footprint does not depend on the calling thread (`Race` measures it
for thread id `0`). -/
def PrimFp (P : PrimTable γ) : Prop :=
  ∀ p sp, P p = some sp → sp.FpOk ∧ ∀ t args a, sp.fp t args a ↔ sp.fp 0 args a

/-- **Open: DRF-SC for the process model, corrected.** `Task.drfSc` with local synchronising
control and honest primitive footprints. -/
def Task.drfScSync : Prop :=
  ∀ {γ : Type} (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (C0 : MtCfg U.St γ sc.S)
    (C : MtCfg U.St γ tso.S),
    EvLocal U → SyncLocal U P → PrimFp P → RaceFree U P base C0 →
      MtReach U tso P base C0.toTso C → C.Drained → MtReach U sc P base C0 C.ofTso

end Silmaril.Process.Mt
