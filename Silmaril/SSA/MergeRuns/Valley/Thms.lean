module

public import Silmaril.SSA.MergeRuns.Valley.Defs
import Silmaril.Proofs.SSA.MergeRuns.Valley

/-!
# A peer can test a temporarily released cell

New Silmaril proofs of Neel Krishnaswami's complete two-thread example
in *ssa-v2*, `notes/lab-assertions-par.md` §7.6. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.MergeRuns
open Nom SepAlg Machine SSA.Std
open Silmaril.SSA.SpawnLaws (PoolFault)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The peer takes and gives back the cell during refill. Without the
empty intermediate part the same walk fails the list criterion. -/
theorem valley_trace (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    let M := (model 𝔸).Mt
    let E := M.threadEnv emp PUnit
    let h := Heap.single l old
    let k := Heap.single l v
    let i := Heap.single l (.num 0)
    let q : E.Q := (testCell l, emp, emp)
    let p : E.Q := ((model 𝔸).exhale .unit (ptF l (.num 0)), i, i)
    let r : E.Q := (Tree.ret PUnit.unit, emp, emp)
    Trace M E D (refillCell l v) h q ∅ ∅ (Tree.ret PUnit.unit) k r
      [h, emp, k] [q, p, r] [(∅, true), (∅, true)] ∧ ¬ Cov E.Fits [h, k] [q, p, r] :=
  Proofs.valley_trace l old v D

/-- The actual pool can exit with the requested value and both unit results. -/
theorem refill_exit (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    (model 𝔸).Mt.PExits D (refillCell l v) (testCell l) (Heap.single l old) ∅
      PUnit.unit PUnit.unit (Heap.single l v) :=
  Proofs.refill_exit l old v D

/-- There is no raw exit of the atomic-write pool, under any schedule. -/
theorem write_no_exit (l : 𝔸) (old v : Val 𝔸) (D B : Finset 𝔸) (y z : PUnit) (w : Heap 𝔸) :
    ¬ (model 𝔸).Mt.PExits D (writeT l v) (testCell l) (Heap.single l old) B y z w :=
  Proofs.write_no_exit l old v D B y z w

/-- No reachable fault masks the refill exit. -/
theorem refill_safe (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    ¬ PoolFault (model 𝔸).Mt false D (refillCell l v) (testCell l) (Heap.single l old) :=
  Proofs.refill_safe l old v D

/-- The write pool neither faults nor diverges. Its peer remains blocked. -/
theorem write_stalls (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    ¬ PoolFault (model 𝔸).Mt false D (writeT l v) (testCell l) (Heap.single l old) ∧
      ¬ (model 𝔸).Mt.PDiv D (writeT l v) (testCell l) (Heap.single l old) :=
  Proofs.write_stalls l old v D

/-- The standard scheduler distinguishes refill and atomic write, including
when the new value equals the old one. -/
theorem refill_ne_write (l : 𝔸) (old v : Val 𝔸) :
    let I := model 𝔸
    I.Mt.out (I.sch.inter (refillCell l v) (testCell l)) (Heap.single l old) ≠
      I.Mt.out (I.sch.inter (writeT l v) (testCell l)) (Heap.single l old) :=
  Proofs.refill_ne_write l old v

end SSA.MergeRuns
