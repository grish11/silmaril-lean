module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Thms
public import Silmaril.SSA.RangeCSL.Thms

/-!
# Byte ranges in Neel Krishnaswami's standard formula language

A range is a separating conjunction of ordinary points-to assertions.
Arithmetic indexes the list of terms. It need not commute with renaming
of the nominal locations those terms denote. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes

open _root_.SSA _root_.SSA.Std
open Silmaril.SSA.RangeCSL (In)
open Silmaril.X86.MemoryModel.Tso (Byte)
noncomputable section

abbrev Locations (Γ : Ctx sig) := Nat → Tm sig .pure Γ (.base SBase.loc)

variable {Γ : Ctx sig}

/-- Use `(body l v d n).fml k` at level `k` in the original fork or mutex rules. -/
def body (l : Locations Γ) (v : Nat → Byte) (d : Nat) : Nat → BodyIn Nat Γ
  | 0 => .emp
  | n + 1 => (body l v d n).star (.pt (l (d + n)) (numT (v (d + n)).toNat))

/-- Only the indicated terms must resolve to the indicated numeric byte addresses. -/
def Resolved (l : Locations Γ) (γ : (model Nat).env Γ) (d n : Nat) : Prop :=
  ∀ x, In d n x → (model Nat).val (l x) γ = x

/-- Concrete standard heap of the exact range, with no token components. -/
def heap (v : Nat → Byte) (d : Nat) : Nat → Heap Nat
  | 0 => Heap.empty
  | n + 1 => (heap v d n).set (d + n) (SchedulerRA.value (v (d + n)))

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes
