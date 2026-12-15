module

public import Silmaril.Machine.MemInterface.V2.Sail.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Thms

/-!
# Scheduling LambdaSSA memory blocks

Each thread runs one existing Sail `MemBlock`. A binding issues exactly one
typed V2 request. Its continuation binds the result at index zero. The
instruction interpretation for LambdaSSA consumes the same event from a
thread's projected word. Memory feasibility is checked on the global word.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockBridge

open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom readWord w64)
open V2.X86 Silmaril.X86.MemoryModel.Tso

abbrev Val := Silmaril.Isotope.Value Atom

/-- Operand decoding and result binding, independent of any memory oracle.
Only successful replies can continue a block. -/
inductive Call : MemOp x86Config → Val → (c : Cmd x86Config) → Reply x86Config c → Val → Prop
  | load (k) (x : Val) (a : BitVec 64) (r : ReadResult 1 0)
      (addr : readWord w64 x = some a) :
      Call (.load k ()) x (.read 1 0 ⟨k, a, ()⟩) (.ok r)
        (.atom ⟨w8, u8ToBV (r.bytes 0)⟩)
  | store (k) (x y : Val) (a : BitVec 64) (b : Byte)
      (addr : readWord w64 x = some a) (byte : readWord w8 y = some b) :
      Call (.store k ()) (.pair x y) (.write 1 0 ⟨k, a, ()⟩ (fun _ => bvToU8 b) Fin.elim0)
        (.ok ()) .unit
  | fence (k) : Call (.fence k) .unit (.barrier k) () .unit

/-- A residual block and its local de Bruijn environment. -/
structure Cursor where
  block : MemBlock x86Config
  env : Env Atom

def Cursor.result (q : Cursor) : Option Val :=
  match q.block with
  | .yield i => some (q.env i)
  | _ => none

/-- Decode one binding. A yield has no successor. -/
def Cursor.next (q : Cursor) : Option (MemOp x86Config × Val × MemBlock x86Config) :=
  match q.block with
  | .yield _ => none
  | .letLoad k sp i rest => some (.load k sp, q.env i, rest)
  | .letStore k sp i j rest => some (.store k sp, .pair (q.env i) (q.env j), rest)
  | .letFence k rest => some (.fence k, .unit, rest)

variable {T : Type}

def thread : Control.Program x86Interface T Cursor where
  silent _ _ _ := False
  issue q _ c r q' := ∃ op arg rest v,
    q.next = some (op, arg, rest) ∧ Call op arg c r v ∧ q' = ⟨rest, extend q.env v⟩

def program : Control.Program x86Interface T (T → Cursor) := thread.interleave

def finished (q : T → Cursor) (v : T → Val) : Prop := ∀ t, (q t).result = some (v t)

/-- Consume exactly the observed event, including the byte returned by a load. -/
def instr (t : T) (op : MemOp x86Config) (arg : Val)
    (es : List (XEvent T)) (v : Val) (tail : List (XEvent T)) : Prop :=
  ∃ c r e, Call op arg c r v ∧ Control.Observes t c r e ∧ es = e :: tail

def replay (q : Cursor) (t : T) (es : List (XEvent T)) (v : Val) : Prop :=
  Tm.Eval (instr t) q.env (q.block.toLambdaSSA x86Config) es v []

/-- Every thread consumes its entire subsequence, in order, with its own return value. -/
def evaluates [DecidableEq T] (q : T → Cursor) (es : List (XEvent T)) (v : T → Val) : Prop :=
  ∀ t, replay (q t) t (es.filter fun e => decide (e.thread = t)) (v t)

namespace SB

/-- The initial arguments are the own address, the other address and one.
After binding the store's unit result, the other address is at index two. -/
def block : MemBlock x86Config :=
  .letStore writeAcc () 0 2 (.letLoad readAcc () 2 (.yield 0))

def addr (t : Bool) : BitVec 64 := if t then 1 else 0

def start (t : Bool) : Cursor :=
  ⟨block, extend (extend (extend (fun _ => .unit) (.atom ⟨w8, 1⟩))
    (.atom ⟨w64, addr (!t)⟩)) (.atom ⟨w64, addr t⟩)⟩

def zeros (_ : Bool) : Val := .atom ⟨w8, 0⟩

def word := Litmus.sbLeft ++ Litmus.sbRight

def finalHeap := writeMem (writeMem Litmus.zeroMem 0 [1]) 1 [1]

end SB
end Silmaril.Machine.MemInterface.V2.Sail.BlockBridge
