module

public import Silmaril.Process.Mt.X86.Acc.Defs
public import Silmaril.Process.Mt.Refine.Thms
import Silmaril.Proofs.Process.Mt.X86.Acc

/-!
# The x86 access lists meet the SC→TSO obligation

`Refine/Thms.tso_safe_sc` pulls safety of the TSO process back to the SC process for an ISA
`U` with `U.PlainOk ScOk`: every plain step keeps the mapping list and, for a known access list
that is neither locked nor fencing, replaying its write set onto the memory before the step
gives the memory after it. This file proves that obligation for the concrete multithreaded
x86-64 ISA `mtX` (proofs in `Silmaril/Proofs/Process/Mt/X86/Acc.lean`).

* `step_acc`: for **every** instruction `Str9FsXN.step` executes (all of its fetch chain:
  `Ext`/`Ext8`, `Ext9`, the string forms, the `Str9Fs` atomic and FS forms, `Sse9`,
  `rep stosd`, `Narrow9`), the extractor `accOf` gives an access list, the step changed bytes
  only in its write set and kept the mapping list (`Memory.WritesWithin`), and replaying the
  write set with the bytes after the step gives the memory after the step. The replay is an
  equation of `Memory`s, by extensionality of `Memory.bytes` (an `ExtHashMap`).
* `acc_isSome`: the extractor is total on decoded instructions (the coverage half of
  `Drf/Proc`'s `Task.x86Acc`).
* `plainOk_of_instr`: **the dispatcher reduction**. Of `mtX`'s outcomes only two are plain
  steps: the thread-local `arch_prctl (ARCH_SET_FS)` (no access list, memory unchanged) and a
  `Str9FsXN` instruction with access list `X.acc c m`. Primitive calls, library steps, other
  system calls and `stop` (undecoded instructions and architectural faults, unchanged) are not
  plain steps, and `PlainOk` asks nothing of them.
* `plainOk_scOk`: `(mtX X.withAcc).PlainOk ScOk`, for every environment `X` (primitives,
  library contracts, ended predicate arbitrary). `plainOk_scOk_none`: the same for an
  environment with no access lists (`mtX`'s default).
* **`tso_safe_sc_x86`**: `tso_safe_sc` for `mtX X.withAcc`, with no hypothesis left on the ISA.
* Locked accesses: `atomic_locked` (each event of an atomic form carries `Atomic9.tag`'s
  `locked` bit), `atomic_barrier` (so a locked form with a memory event is a barrier: `tso`
  runs it on a drained buffer; fences are `fence` events, barriers by definition).
  `ext8_not_barrier`: every `Ext`/`Ext8` instruction is a plain unlocked access list, so `tso`
  buffers its writes (the extractor does not make everything a barrier).

**Not claimed.** `EvLocal` of the extractor (`Task.x86Acc`) stays open: the read sets of the
string, `rep stosd` and `Narrow9` lists are not proved, and the instruction fetch is not among
the loads. Reflection along `scTso` (DRF-SC, `Task.drfSc`) and the many-thread to one-thread
functor are separate.
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86.MemEvent (writeSet)

variable {γ : Type}

/-- **Every executed instruction has an extracted access list whose write set is exact**:
the step kept the mapping list, changed bytes only in the write set, and replaying the write
set onto the memory before the step gives the memory after it. -/
theorem step_acc {c : Core} {m : Memory} {y : Silmaril.X86.Sse9.XState}
    (h : Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y) :
    ∃ es, accOf c m = some es ∧ Memory.WritesWithin m y.m.memory (writeSet es) ∧
      overlay m (writesOf es y.m.memory) = y.m.memory :=
  Silmaril.Proofs.Process.Mt.X86.Acc.step_acc_ww h

/-- The extractor gives an access list for every instruction `Str9FsXN` executes. -/
theorem acc_isSome {c : Core} {m : Memory}
    (h : (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩).isSome) : (accOf c m).isSome :=
  Silmaril.Proofs.Process.Mt.X86.Acc.acc_isSome h

/-- **The dispatcher reduction**: a side condition holds of every plain step of `mtX X` once it
holds of the `arch_prctl` step (memory unchanged, no access list) and of every `Str9FsXN`
instruction with its access list `X.acc c m`. -/
theorem plainOk_of_instr {Ok : PlainCond} (X : Env γ) (hsys : ∀ t m, Ok t none m m)
    (hins : ∀ t (c : Core) m y, Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y →
      Ok t (X.acc c m) m y.m.memory) :
    UIsa.PlainOk Ok (mtX X) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_of_instr X hsys hins

/-- **The concrete x86 ISA, with the extracted access lists, meets `ScOk`.** -/
theorem plainOk_scOk (X : Env γ) : UIsa.PlainOk ScOk (mtX X.withAcc) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_scOk X

/-- With no access lists (every instruction a barrier), `mtX` meets `ScOk` too. -/
theorem plainOk_scOk_none (X : Env γ) (hX : X.acc = fun _ _ => none) :
    UIsa.PlainOk ScOk (mtX X) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_scOk_none X hX

/-- **Safety of the multithreaded x86 process under x86-TSO pulls back to SC**: if no
configuration the TSO process reaches from `C0` (empty store buffers) faults, then no
configuration the SC process reaches from `C0` faults. `tso_safe_sc` with `plainOk_scOk`. -/
theorem tso_safe_sc_x86 (X : Env γ) {P : PrimTable γ} {base : Base γ}
    {C0 : MtCfg (mtX X.withAcc).St γ sc.S}
    (hsafe : ∀ D, MtReach (mtX X.withAcc) tso P base { C0 with ms := ⟨C0.ms, fun _ => []⟩ } D →
      ¬ MtFault (mtX X.withAcc) tso P D)
    {C : MtCfg (mtX X.withAcc).St γ sc.S} (hr : MtReach (mtX X.withAcc) sc P base C0 C) :
    ¬ MtFault (mtX X.withAcc) sc P C :=
  tso_safe_sc (plainOk_scOk X) hsafe hr

/-- Each event of an atomic form carries the form's `locked` tag. -/
theorem atomic_locked (i : Silmaril.X86.Atomic9.New) (s : Silmaril.X86.State)
    (next : Silmaril.X86.Word) :
    ∀ e ∈ Silmaril.X86.MemEvent.atomic9NewAccesses i s next,
      e.locked = (Silmaril.X86.Atomic9.tag i).locked :=
  Silmaril.Proofs.Process.Mt.X86.Acc.atomic_locked i s next

/-- **A locked atomic form is a barrier** (`tso` runs it on a drained buffer). -/
theorem atomic_barrier (i : Silmaril.X86.Atomic9.New) (s : Silmaril.X86.State)
    (next : Silmaril.X86.Word) (hl : (Silmaril.X86.Atomic9.tag i).locked = true)
    (hne : Silmaril.X86.MemEvent.atomic9NewAccesses i s next ≠ []) :
    barrier (Silmaril.X86.MemEvent.atomic9NewAccesses i s next) = true :=
  Silmaril.Proofs.Process.Mt.X86.Acc.atomic_barrier i s next hl hne

/-- **Plain instructions are buffered**: every `Ext`/`Ext8` access list is unlocked and has no
fence. -/
theorem ext8_not_barrier (i : Silmaril.X86.Ext8.Instr) (s : Silmaril.X86.State) (n : Nat) :
    barrier (Silmaril.X86.MemEvent.ext8Accesses i s n) = false :=
  Silmaril.Proofs.Process.Mt.X86.Acc.ext8_not_barrier i s n

end Silmaril.Process.Mt.X86
