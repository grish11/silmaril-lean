module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.Thms
public import Silmaril.Libc.Ptmalloc.Version.Facts
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Step

/-! # The pinned `step` block refines the IR's `step` block

`step_code` checks the block's 20 bytes against the hashed pinned file (through its program
header 3, the executable `PT_LOAD`); `step_decode` decodes them with the repository's x86
decoder; `step_refines` runs the three decoded instructions (`Atomic9.exec`, at any load base
`base`) and matches the IR: the machine's two loads are the IR's `next` and `cursor` answers,
and the machine stops at the program point of the block the IR continues with, with `rbx`
holding the IR's current arena.

**Proof boundary.**
* Fetch is not covered: the theorems execute decoded instructions; that the process image at
  `base + stepAddr` holds these bytes (loader, mapping, permissions) is a separate obligation,
  as in `Silmaril.Elf.Staged.Pinned.GlibcLibc.MutexUnlock`.
* Only the `step` block is binary-validated. `head` (the `lock cmpxchg` trylock), `avoid` and
  `wait` are source-guided: their addresses and shapes are recorded in `Pinned.Defs` from the
  disassembly, not proved.
* `source_guided_facts` relates the addresses to the untrusted debug-file facts
  (`facts239`); it checks agreement with those generated numbers, not that they are right.
* The loads are single machine loads of 8 bytes, taken from one sequential `Memory`. That a
  concurrent load returns a whole value some thread stored (no tearing) needs 8-byte alignment
  of `rbx + 0x870` and of `next_to_use`: `Published.aligned` provides it for arenas, and for the
  cursor it is `0x20b168 % 8 = 0` plus a page-aligned load base. The aligned-load behaviour
  itself, and which stored value a load may see, are **not** proved here under the
  `Process.Mt` x86-TSO model; they are assumptions of how the IR's answers are read.
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.Elf Silmaril.Elf.Staged.Reader Silmaril.Elf.Staged.Pinned.GlibcLibc
open Silmaril.X86 Silmaril.X86.Ext
open Silmaril.Process (Memory)

/-- The bytes at `stepAddr` are the hashed file's. -/
theorem step_code : CodeAt F stepAddr stepBytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3) (by decide +kernel)
    (by decide +kernel)

/-- They decode to `loadNext; cmpCursor; jneHead`, ending exactly at the block's end. -/
theorem step_decode :
    Atomic9.decode stepBytes = some (loadNext, 7) ∧
      Atomic9.decode (stepBytes.drop 7) = some (cmpCursor, 7) ∧
      Atomic9.decode (stepBytes.drop 14) = some (jneHead, 6) ∧ stepBytes.length = 20 := by
  decide +kernel

/-- **Block refinement.** From `base + stepAddr`, with the loads of `rbx->next` and of the
cursor returning `n` and `c`, the block retires to `stepPost` at the program point of the IR
block that `block av (.step, rbx)` continues with on answers `n` and `c`. -/
theorem step_refines (av : Addr) (base : Word) (s : State) (m : Memory) (n c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 stepAddr)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = some n)
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c) :
    ∃ p : Pc, (block av (.step, (s.read .rbx).toNat)).Runs
        [⟨.next (s.read .rbx).toNat, n.toNat⟩, ⟨.cursor, c.toNat⟩] (.inl (p, n.toNat)) ∧
      stepRun s m = .ok (stepPost s n c (base + BitVec.ofNat 64 (pcAddr p))) m :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.step_refines av base s m n c rip hn hc

/-- The machine's `next` load is the IR's footprint for `next`, when the arena's record does not
wrap the address space. -/
theorem next_footprint (a : Word) (h : a.toNat + nextOff < 2 ^ 64) :
    ((a + 0x870#64).toNat, 8) = (Req.next a.toNat).footprint cursorAddr :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.next_footprint a h

/-- The addresses agree with the generated debug-file facts (untrusted; see `Pinned.Defs`):
the block lies in `arena_get2`, the cursor is `next_to_use`, the link offset is
`malloc_state.next`, and the cursor is 8-aligned. -/
theorem source_guided_facts :
    Versions.facts239.lookup "sym:arena_get2" = some 0xaa3e0 ∧
      Versions.facts239.lookup "size:arena_get2" = some 0x4f1 ∧
      0xaa3e0 ≤ headAddr ∧ stepAddr + stepBytes.length ≤ 0xaa3e0 + 0x4f1 ∧
      Versions.facts239.lookup "sym:next_to_use" = some cursorAddr ∧
      Versions.facts239.lookup "malloc_state.next" = some nextOff ∧
      Versions.facts239.lookup "sizeof:malloc_state" = some stateSize ∧
      cursorAddr % 8 = 0 := by
  decide +kernel

end Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
