module

public import Silmaril.Process.Mt.Drf.Sync.Defs

/-!
# Countermodels to `Task.drfSc` (definitions)

Two variants of one store-buffering process, run by threads `1` and `2` over a memory with one
writable region `[0, 64)` and no backed bytes.

* Thread `1` at pc `0` stores the byte `1` at address `10` (a plain store: under `tso` it goes
  to the store buffer), then at pc `1` loads address `20` (a plain load): pc `2` if it did not
  see `1` there, pc `3` if it did.
* Thread `2` at pc `0` calls primitive `0`, which writes the byte `1` at address `20`.
  * `fetch` variant (`v = false`): the call is offered only while address `10` does not hold
    `1` (as if address `10` were part of the instruction thread `2` fetches); the primitive's
    footprint is `{20}`, and it respects it. Thread `2` goes to pc `1`.
  * `fp` variant (`v = true`): the call is always offered; the primitive declares the empty
    footprint, returns `1` iff address `10` holds `1`, and writes address `20` anyway. Thread
    `2` goes to pc `1` on `0`, pc `2` otherwise.

In both, under `tso` thread `1` can end at pc `2` and thread `2` at pc `1` (both missed the
other's write), which no SC run reaches; and the process is race-free, because the conflicting
read of address `10` is invisible to `Race`.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Sync.Counter

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.X86.MemEvent (Event)

/-- Thread `1`'s store: one byte at address `10`. -/
def stEv : Event := ⟨.store, 10, 1, false⟩

/-- Thread `1`'s load: one byte at address `20`. -/
def ldEv : Event := ⟨.load, 20, 1, false⟩

/-- `m` with the byte `1` at address `a`. -/
def set1 (a : Nat) (m : Memory) : Memory := { m with bytes := Memory.install m.bytes a [1] }

/-- Address `a` holds the byte `1`. -/
def Is1 (m : Memory) (a : Nat) : Prop := m.bytes[a]? = some 1

instance (m : Memory) (a : Nat) : Decidable (Is1 m a) := inferInstanceAs (Decidable (_ = _))

/-- The steps of the toy ISA, variant `v`. -/
inductive CxStep : Bool → Nat → Nat → Memory → Unit → UOut Nat Unit → Prop
  | store {v m} (hp : m.permits .write 10 = true) :
      CxStep v 1 0 m () (.step 1 (some [stEv]) (set1 10 m))
  | load0 {v m} (h : ¬ Is1 m 20) : CxStep v 1 1 m () (.step 2 (some [ldEv]) m)
  | load1 {v m} (h : Is1 m 20) : CxStep v 1 1 m () (.step 3 (some [ldEv]) m)
  | fetch {m} (h : ¬ Is1 m 10) : CxStep false 2 0 m () (.prim 0 [] fun _ => 1)
  | call {m} : CxStep true 2 0 m () (.prim 0 [] fun w => if w = 0 then 1 else 2)

/-- The toy ISA, variant `v`. -/
def cx (v : Bool) : UIsa Unit where
  St := Nat
  step := CxStep v

/-- The `fetch` variant's primitive: writes address `20`, within its footprint `{20}`. -/
def spFetch : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 := ret = 0 ∧ sh2 = { sh with mem := set1 20 sh.mem }
  fp _ _ a := a = 20

/-- The `fp` variant's primitive: declares no footprint, reads address `10`, writes address
`20`. -/
def spFp : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 :=
    ret = (if Is1 sh.mem 10 then 1 else 0) ∧ sh2 = { sh with mem := set1 20 sh.mem }
  fp _ _ _ := False

/-- The primitive table of variant `v`: primitive `0` only. -/
def cxP (v : Bool) : PrimTable Unit := fun p =>
  if p = 0 then some (if v then spFp else spFetch) else none

/-- One writable region `[0, 64)`, no backed bytes. -/
def m0 : Memory := ⟨[⟨0, 64, ⟨true, true, false⟩⟩], {}⟩

/-- Threads `1` and `2` running at pcs `p1` and `p2`. -/
def thf (p1 p2 : Nat) : Nat → Option (TRec Nat) := fun t =>
  if t = 1 then some { st := .run p1 } else if t = 2 then some { st := .run p2 } else none

/-- The start: both threads at pc `0`. -/
def cxC0 : MtCfg Nat Unit sc.S := ⟨thf 0 0, m0, {}, (), true, none⟩

end Silmaril.Process.Mt.Sync.Counter
