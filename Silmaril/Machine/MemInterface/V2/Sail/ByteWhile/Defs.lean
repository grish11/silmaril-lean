module

public import Silmaril.Machine.MemInterface.V2.Sail.While.Thms
public import Silmaril.Semantics.While.Expressions.Defs

/-!
# Shared-byte WHILE with Sail V2 memory

Identifiers name shared bytes. The address map may alias. Each variable
occurrence makes its own untagged read. Operands are evaluated strictly
from left to right, including both operands of a Boolean connective. A
failed access blocks the current branch. An assignment evaluates its right
side before issuing a separate store. Neither expressions nor assignments
are atomic. Extension leaves issue barriers from the chosen fence alphabet.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ByteWhile

open Silmaril.Semantics.While (VExpr BExpr Atom Program PProgram)
open Free (FreeI)
open Fence (BaseConfig)

variable {I : Interface.{0, 0}} {A B C ι K : Type} {base : BaseConfig}

/-- Static metadata and variable layout, independent of the fence alphabet. -/
structure Layout (base : BaseConfig) (ι : Type) where
  address : ι → BitVec base.addrSize
  space : base.addrSpace
  readKind : base.memAcc
  writeKind : base.memAcc

def x86 (address : ι → BitVec 64) : Layout X86.x86BaseConfig ι :=
  ⟨address, (), X86.readAcc, X86.writeAcc⟩

abbrev Eval (base : BaseConfig) (K A : Type) :=
  FreeI (interface (base.withBarrier K)) (Option A)

/-- Sequence only successful computations. -/
def bindSome (a : FreeI I (Option A)) (k : A → FreeI I (Option B)) : FreeI I (Option B) :=
  a >>= fun v => match v with
    | none => .ret none
    | some x => k x

def binary (op : A → B → C) (l : FreeI I (Option A)) (r : FreeI I (Option B)) :
    FreeI I (Option C) :=
  bindSome l fun x => bindSome r fun y => .ret (some (op x y))

def load (m : Layout base ι) (x : ι) : Eval base K UInt8 :=
  .request (.read 1 0 ⟨m.readKind, m.address x, m.space⟩) fun
    | .ok r => .ret (some (r.bytes 0))
    | .error _ => .ret none

def store (m : Layout base ι) (x : ι) (v : UInt8) : Eval base K Unit :=
  .request (.write 1 0 ⟨m.writeKind, m.address x, m.space⟩ (fun _ => v) Fin.elim0) fun
    | .ok _ => .ret (some ())
    | .error _ => .ret none

def value (m : Layout base ι) : VExpr ι UInt8 → Eval base K UInt8
  | .val v => .ret (some v)
  | .var x => load m x
  | .bin op l r => binary op (value m l) (value m r)

def guard (m : Layout base ι) : BExpr ι UInt8 → Eval base K Bool
  | .lit b => .ret (some b)
  | .rel op l r => binary op (value m l) (value m r)
  | .not b => bindSome (guard m b) fun v => .ret (some (!v))
  | .conn op l r => binary op (guard m l) (guard m r)

def atom (m : Layout base ι) : Atom ι UInt8 K → Eval base K Unit
  | .assign x e => bindSome (value m e) (store m x)
  | .extra k => .request (.barrier k) fun _ => .ret (some ())

def parallel (m : Layout base ι) (p : PProgram ι UInt8 K) :
    While.Code (interface (base.withBarrier K)) :=
  While.lower (atom m) (guard m) p

def sequential (m : Layout base ι) (p : Program ι UInt8 K) :
    While.Code (interface (base.withBarrier K)) :=
  parallel m p.toPar

end Silmaril.Machine.MemInterface.V2.Sail.ByteWhile
