module

public import Silmaril.Process.Mt.X86.Defs

/-!
# Access lists for the multithreaded x86-64 process

`mtX X` runs a plain `Str9FsXN` instruction with the access list `X.acc c m` (`Mt/X86`). The
default, `none` everywhere, is sound but makes every instruction a barrier under `tso`. This
file gives the **access-list extractor** `accOf`: it follows `Str9FsXN.step`'s fetch chain
branch for branch and returns, for the instruction that branch executes, the access list
`MemEvent` defines for it, or one defined here for the forms `MemEvent` does not cover:

| branch of `Str9FsXN.step`            | access list                                    |
|--------------------------------------|------------------------------------------------|
| `Open.step` (`Ext`, `Ext8`)          | `MemEvent.ext8Accesses`                         |
| `Ext9` new forms                     | `MemEvent.ext9NewAccesses`                      |
| string forms (`movsb`, `rep movsq`, `rep stosq`) | `strAccesses` (here)                |
| `Str9Fs` atomic forms (`lock`, `xchg`, fences) | `MemEvent.atomic9NewAccesses` (locked tags) |
| `Str9Fs` FS forms                    | `MemEvent.ext9Accesses` on the FS-relocated core |
| `Sse9` forms                         | `MemEvent.sse9Accesses`                         |
| `rep stosd`                          | `stosdAccesses` (here)                          |
| `Narrow9` forms                      | `narrowAccesses` (here)                         |

A branch whose fetch fails (not executable) has no step, and gets `none`. So every
instruction `Str9FsXN` executes gets a known access list (`Acc/Thms`: `step_acc`), and no
family falls back to `none`.

`withAcc X` is the executable's environment with these access lists. `Acc/Thms` proves that
its plain steps satisfy `ScOk` (`plainOk_scOk`), which is the hypothesis of
`Refine/Thms.tso_safe_sc`, and instantiates that theorem (`tso_safe_sc_x86`).

**What is claimed of these lists.** The *write sets* are proved: for every step, the memory
after it changed only bytes of the write set, kept the mapping list, and has every byte of the
write set backed, so replaying the write set (`writesOf`) onto the memory before the step
gives the memory after it. The *read sets* are `MemEvent`'s for the families it covers (proved
local there); for the three families defined here they are written from the semantics and not
proved exact. The instruction fetch is **not** among the loads. So `EvLocal` for this extractor
(`Drf/Proc`'s `Task.x86Acc`) remains open; it needs the read sets and the fetch.

The `locked` tags are `Atomic9.tag`'s: the `lock`-prefixed forms, `xchg` with a memory operand
(implicitly locked) and `xadd`/`cmpxchg` under `lock` are locked, and fences are `fence` events,
so all of them are barriers (`Acc/Thms`: `atomic_barrier`).
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86 (Word State)
open Silmaril.X86.MemEvent (Event rmEv rm8Ev ext8Accesses ext9Accesses ext9NewAccesses
  atomic9NewAccesses sse9Accesses openFetch)

/-- The access list of one step of a string form: `movsb` loads a byte at `rsi` and stores
one at `rdi`; one element of `rep movsq` (`rcx ≠ 0`) loads eight bytes at `rsi` and stores
eight at `rdi`; one element of `rep stosq` stores eight bytes at `rdi`. With `rcx = 0` the `rep`
forms only advance `rip`. -/
def strAccesses (i : Silmaril.X86.Str9.Str) (s : State) : List Event :=
  match i with
  | .movsb => [⟨.load, (s.read .rsi).toNat, 1, false⟩, ⟨.store, (s.read .rdi).toNat, 1, false⟩]
  | .repMovsq =>
    if s.read .rcx = 0 then []
    else [⟨.load, (s.read .rsi).toNat, 8, false⟩, ⟨.store, (s.read .rdi).toNat, 8, false⟩]
  | .repStosq => if s.read .rcx = 0 then [] else [⟨.store, (s.read .rdi).toNat, 8, false⟩]

/-- The access list of one element of `rep stosd`: four bytes stored at `rdi` (`rcx ≠ 0`). -/
def stosdAccesses (s : State) : List Event :=
  if s.read .rcx = 0 then [] else [⟨.store, (s.read .rdi).toNat, 4, false⟩]

/-- The access list of a `Str9Fs` new form executed with length `len`: an atomic form's
(locked tags from `Atomic9.tag`), or the `Ext9` instruction's on the core whose `fsBase` is the
linear address of the FS-relative operand (as `Str9Fs.execFs` runs it). -/
def str9FsNewAccesses (i : Silmaril.X86.Str9Fs.New) (s : State) (len : Nat) : List Event :=
  match i with
  | .atomic i => atomic9NewAccesses i s (s.rip + BitVec.ofNat 64 len)
  | .fs i m =>
    ext9Accesses i { s with fsBase := s.fsBase + m.addr s (s.rip + BitVec.ofNat 64 len) } len

/-- The access list of a `Narrow9` form. A shift or rotate by a masked count of `0` reads its
destination and writes nothing; otherwise it is a read-modify-write. ADC/SBB read-modify-write
their destination and load a memory source. -/
def narrowAccesses (i : Silmaril.X86.Narrow9.New) (s : State) (next : Word) : List Event :=
  match i with
  | .shift16 _ dst count =>
    if Silmaril.X86.Narrow9.maskedCount count s = 0 then rmEv .load false 2 dst s next
    else rmEv .rmw false 2 dst s next
  | .rot8 _ dst count =>
    if Silmaril.X86.Narrow9.maskedCount count s = 0 then rm8Ev .load false dst s next
    else rm8Ev .rmw false dst s next
  | .adc8 _ dst _ => rm8Ev .rmw false dst s next
  | .adc8R _ _ src => rm8Ev .load false src s next
  | .adc8A .. => []
  | .adc8I _ dst _ => rm8Ev .rmw false dst s next
  | .adc16 _ dst _ => rmEv .rmw false 2 dst s next
  | .adc16R _ _ src => rmEv .load false 2 src s next
  | .adc16A .. => []
  | .adc16I _ dst _ => rmEv .rmw false 2 dst s next

/-- **The access-list extractor**: the access list of the instruction `Str9FsXN.step` executes
at core `c` on memory `m`, following its fetch chain (`none` where the fetch fails). -/
def accOf (c : Core) (m : Memory) : Option (List Event) :=
  let s := c.core
  let a := s.rip.toNat
  match Silmaril.X86.Ext8.fetch m a with
  | .inl .undecodable =>
    match Silmaril.X86.Ext9.fetchNew m a with
    | some (some (i, n)) => some (ext9NewAccesses i s (s.rip + BitVec.ofNat 64 n))
    | some none => none
    | none =>
      match Silmaril.X86.Str9.fetchStr m a with
      | some (some (i, _)) => some (strAccesses i s)
      | some none => none
      | none =>
        match Silmaril.X86.Str9Fs.fetchNew m a with
        | some (some (i, n)) => some (str9FsNewAccesses i s n)
        | some none => none
        | none =>
          match Silmaril.X86.Sse9.fetchSse m a with
          | some (some (i, n)) => some (sse9Accesses i s (s.rip + BitVec.ofNat 64 n))
          | some none => none
          | none =>
            match Silmaril.X86.Str9FsX.fetchStosd m a with
            | some (some _) => some (stosdAccesses s)
            | some none => none
            | none =>
              match Silmaril.X86.Narrow9.fetchNew m a with
              | some (some (i, n)) => some (narrowAccesses i s (s.rip + BitVec.ofNat 64 n))
              | _ => none
  | _ => (openFetch m a).map fun p => ext8Accesses p.1 s p.2

/-- The executable's environment with the extracted access lists. -/
def Env.withAcc {γ : Type} (X : Env γ) : Env γ := { X with acc := accOf }

end Silmaril.Process.Mt.X86
