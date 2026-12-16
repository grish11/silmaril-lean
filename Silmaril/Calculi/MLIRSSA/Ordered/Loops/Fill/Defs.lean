module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Deterministic
public import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Defs

/-! # A descending array fill using the initialized i64 MemRef dialect -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Fill

open Silmaril.SSA.RVSDG (Dialect Origin)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open Silmaril.SSA.RVSDG.NestedTheta (identityPorts)
open Silmaril.MLIR.MemRef (ValueType Buffer Word)
open Ordered.Examples (args storeArgs inputs)

abbrev returns (cells : Nat) : Row (ValueType cells) := .control 2 :: args cells

/-- Only the latch is new. Its optional diagnostic is separate from
the in-bounds memory instructions. -/
inductive Op (cells : Nat) : Dialect (ValueType cells) PUnit where
  | memory {a b} (f : MLIR.MemRef.Op cells a b) : Op cells a b
  | latch : Op cells (args cells) (returns cells)

def previous {n : Nat} (i : Fin n) : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

/-- A failing latch reports the current index. The preceding store
has already completed. Otherwise stop at index zero. -/
def model (n : Nat) (fail : Fin n → Bool) : Ordered.Model (Op n) where
  value := MLIR.MemRef.Value n
  State := Buffer n
  Fault := Fin n
  step
    | .memory f, x, s =>
      let y := (MLIR.MemRef.model n).effect f x s
      .ok y.1 y.2
    | .latch, .cons w (.cons r (.cons i .nil)), s =>
      if fail i then .error i s
      else .ok (.cons ⟨if (i : Fin n).val = 0 then 0 else 1⟩
        (.cons w (.cons r (.cons (previous i) .nil)))) s

def body (n : Nat) : Ordered.Block (Op n) [args n] (returns n) :=
  ⟨.prim (.memory .store) (storeArgs n)
    (.prim .latch ((identityPorts (args n)).map fun _ => Origin.output (past := [args n, []]) 0)
      (.yield ((identityPorts (returns n)).map fun _ => Origin.output (past := [args n, [], returns n]) 2))),
    trivial⟩

/-- Discard the final carry. The updated buffer is still observable. -/
def code (n : Nat) : Code (Op n) [args n] [] :=
  .feedback (storeArgs n) (body n).val (.yield .nil)

def clean (n : Nat) := model n (fun _ => false)

variable {n : Nat}

def start (w : Word) (i : Fin n) (s : Buffer n) : Carry (deterministic (clean n)) (args n) :=
  ((inputs w i).1, s)

/-- A pointwise specification independent of the order of the stores. -/
def filled (w : Word) (i : Fin n) (s : Buffer n) : Buffer n :=
  ⟨fun j => if j.val ≤ i.val then w else s.cell j⟩

def put (w : Word) (i : Fin n) (s : Buffer n) : Buffer n := ⟨Function.update s.cell i w⟩

end Silmaril.MLIRSSA.Ordered.Loops.Fill
