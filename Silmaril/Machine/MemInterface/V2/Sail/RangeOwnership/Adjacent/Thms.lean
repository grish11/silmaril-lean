module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Runs

/-! # Typed adjacent writes and readback after join
New Silmaril proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (entry)
open _root_.SSA.RAModelBridge (Certified)
open Silmaril.X86.MemoryModel.Tso RaceUB
open InfiniteScheduler (raw)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Krishnaswami’s original rules type the two-input region in either mode. -/
theorem derived (μ : Mode) :
    CDerOn (specs A) (eff A) (ax A) CRule.NoEqEffect
      (.reg μ (.arr (Ty.base SBase.val) post Fx.one) program pre effect) :=
  Proofs.derived μ

/-- The entry assertion splits a two-byte range under the root obligation. -/
theorem pre_range (a : Nat) :
    pre (A := Nat) = ((Bytes.body (locations a) (fun _ => 0) a 2).fml 0).assn.star
      (Ref.obsA (thr Nat) inputs ⊤ ∅) :=
  Proofs.pre_range a

/-- The terms select consecutive numeric addresses at this input. -/
theorem resolved (a : Nat) : Bytes.Resolved (locations a) (env a) a 2 :=
  Proofs.resolved a

/-- An aliased pair cannot satisfy the entry assertion, in any heap. -/
theorem pre_disjoint {h : Heap Nat} {γ : (model Nat).env inputs}
    (ok : h ∈ entry (pre.sat γ)) : γ.2 ≠ γ.1.2 :=
  Proofs.pre_disjoint ok

/-- The concrete starting heap satisfies the separating precondition. -/
theorem pre_holds (a : Nat) : heap a ∈ entry (pre.sat (env a)) :=
  Proofs.pre_holds a

/-- The actual source cut is certified by the partial derivation. -/
theorem certified (a : Nat) : Certified 0 (source a) :=
  Proofs.certified a

/-- The initial byte map has the exact source representation. -/
theorem agrees (a : Nat) : SchedulerRA.agrees (bytes a) (heap a) :=
  Proofs.agrees a

/-- The erased source trees contain no private lock operations. -/
theorem static (a : Nat) : Static (MixedScheduler.site (source a)) :=
  Proofs.static a

/-- All raw interleavings are free of reachable races, even on tentative replies. -/
theorem drf (a : Nat) (p : Policy) (b : RaceLadder.Model) :
    ¬ RaceUB.Fault (Protocol.schedule (raw 0)) id p (RangeOwnership.step b) (initial a) (origin b (bytes a)) :=
  program_drf (certified a) (agrees a) (static a) (initial a).2 p b

/-- The adjacent writes need no HB edge. Their footprints do not overlap. -/
theorem separated (a : Nat) (p : Policy) :
    ¬ HB (.store (a + 2) a [1]) [] (.store 0 (a + 1) [2]) ∧
    conflicts p (.store (a + 2) a [1]) (.store 0 (a + 1) [2]) = false :=
  Proofs.separated a p

/-- The join orders the parent’s load after the child’s store in either schedule. -/
theorem read_ordered (a : Nat) (first : Bool) :
    HB (.store (a + 2) a [1])
      ((if first then [.mem (.store 0 (a + 1) [2])] else []) ++
        [.sync (a + 2) .finish, .sync 0 (.join (a + 2))]) (.load 0 a [1]) :=
  Proofs.read_ordered a first

/-- Both orders occur, uninstrumented and checked, with identical returned bytes. -/
theorem runs (a : Nat) (first : Bool) (fits : a + 1 < 2 ^ 64) :
    ∃ y o r, At 0 (initial a).1 (bytes a) o ∧ y.1.pool.Done (Val.num 1) ∧
      y.2.status (a + 2) = .joined ∧ Visible.Runs (Protocol.schedule (raw 0)) (initial a) (word a first) y ∧
      ∀ b p, MixedScheduler.Checked b p 0 (label (initial a) o) (label y r) (bytes a) (word a first) (result a) :=
  Proofs.runs a first fits

/-- The same observations give genuine exits in the RA bridge and pinned standard machine. -/
theorem exits (a : Nat) (first : Bool) (fits : a + 1 < 2 ^ 64) :
    ∃ B d, MixedScheduler.Path 0 (source a) (word a first) B d ∧
      SchedulerRA.agrees (result a) d.mem.heap ∧ RAModelBridge.Exits 0 (source a) B (.num 1) d ∧
      (model Nat).Mt.withSched.Exits (SSA.run (source a).pool) (heap a) B (.num 1) d.mem.heap :=
  Proofs.exits a first fits

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent
