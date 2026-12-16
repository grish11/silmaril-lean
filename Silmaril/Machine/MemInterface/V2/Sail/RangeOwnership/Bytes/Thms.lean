module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Ranges

/-! # Splitting a standard heap into byte ranges
New Silmaril proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.SSA.RangeCSL (In)
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg

variable {Γ : Ctx sig} {l : Locations Γ} {γ : (model Nat).env Γ} {v : Nat → Byte} {d n x : Nat}

/-- The original CSL assertions split at any offset, before fixing an environment. -/
theorem split (l : Locations Γ) (v : Nat → Byte) (d n m k : Nat) :
    ((body l v d (n + m)).fml k).assn =
      ((body l v d n).fml k).assn.star ((body l v (d + n) m).fml k).assn :=
  Proofs.split l v d n m k

/-- Reduce a single byte to the standard points-to assertion. -/
theorem singleton (l : Locations Γ) (v : Nat → Byte) (d k : Nat) :
    ((body l v d 1).fml k).assn =
      ((BodyIn.pt (𝔸 := Nat) (l d) (numT (v d).toNat)).fml k).assn :=
  Proofs.singleton l v d k

/-- At a resolved input this formula denotes exactly the numeric heap and no tokens. -/
theorem meaning (located : Resolved l γ d n) (p : Piece) :
    p ∈ ((body l v d n).at γ).sem ↔ p = statePart (heap v d n) :=
  Proofs.meaning located p

/-- The concrete domain is the half-open interval. -/
theorem keys : x ∈ (heap v d n).dom ↔ In d n x :=
  Proofs.keys

/-- Pointwise numerical encoding including absence outside the interval. -/
theorem lookup (v : Nat → Byte) (d n x : Nat) :
    (heap v d n).val x = if In d n x then some (SchedulerRA.value (v x)) else none :=
  Proofs.lookup v d n x

/-- Full-share ranges and standard heap ranges have the same byte projection. -/
theorem whole (v : Nat → Byte) (d n x : Nat) :
    (heap v d n).val x = ((Silmaril.SSA.RangeCSL.slice Silmaril.SSA.RangeCSL.whole d n v).get x).map
      (fun b => SchedulerRA.value b.fml) :=
  Proofs.whole v d n x

/-- Join two concrete pieces of the same view. -/
theorem adjacent (v : Nat → Byte) (d n m : Nat) :
    Join (heap v d n) (heap v (d + n) m) (heap v d (n + m)) :=
  Proofs.adjacent v d n m

/-- Two nonempty standard ranges in a separating join cannot intersect. -/
theorem nonalias {v' : Nat → Byte} {d' n' : Nat} {w : Heap Nat}
    (hj : Join (heap v d n) (heap v' d' n') w) :
    n = 0 ∨ n' = 0 ∨ d + n ≤ d' ∨ d' + n' ≤ d :=
  Proofs.nonalias hj

/-- A store inside the range is an actual standard action and keeps the entire frame. -/
theorem store_frame {f w : Heap Nat} (j : Join (heap v d n) f w)
    (hx : In d n x) (b : Byte) :
    (model Nat).Mt.ActStep (writeA x (SchedulerRA.value b)) w ∅ .unit (w.set x (SchedulerRA.value b)) ∧
      Join (heap (Function.update v x b) d n) f (w.set x (SchedulerRA.value b)) :=
  Proofs.store_frame j hx b

/-- Every byte of an owned subrange uses the channel of the containing pool slot. -/
theorem permission {X : Type} {s : RAModelBridge.Parts Nat X} {g p : Piece} {o : MixedScheduler.Rights}
    {i : Pool.Slot Nat} {t : RAModelBridge.Owner Nat} (acc : Accounts s g o) (who : RAModelBridge.owner i = some t)
    (located : Resolved l γ d n) (has : p ∈ ((body l v d n).at γ).sem) (part : Sub p.1 (s.part g i).1)
    (inside : In d n x) : o x = channel t :=
  Proofs.permission acc who located has part inside

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes
