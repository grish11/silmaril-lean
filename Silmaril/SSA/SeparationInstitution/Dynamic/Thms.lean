module

public import Silmaril.SSA.SeparationInstitution.Dynamic.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.Native.Dynamic

/-!
# Two total programs in Neel Krishnaswami's standard heap model

The two-lock program and its proof are new. The second program and
derivation are Krishnaswami's `Std.prog2` and `Std.prog2_der`.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.Dynamic

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

theorem child_total :
    Concurrent.Region .tot (finish 𝔸 2) (child 𝔸) (obsA (Std.thr 𝔸) [] 2 ∅) :=
  Proofs.SSA.SeparationInstitution.Dynamic.child_total 𝔸

theorem program_total :
    Concurrent.Region .tot (finish 𝔸 ⊤) (program 𝔸) (obsA (Std.thr 𝔸) [] ⊤ ∅) :=
  Proofs.SSA.SeparationInstitution.Dynamic.program_total 𝔸

theorem scheduled_total :
    Native.Runs (Std.model 𝔸).Mt.withSched .tot (scheduled 𝔸) {emp}
      (Machine.plus (exitPostT (Assn.emp : CAssn (Std.thr 𝔸) [.unit]))) :=
  Proofs.SSA.SeparationInstitution.Dynamic.scheduled_total 𝔸

/-- There is a finite exit with any initial heap as frame. -/
theorem exits (g : Heap 𝔸) :
    ∃ B x w, (Std.model 𝔸).Mt.withSched.Exits (scheduled 𝔸) g B x w :=
  Concurrent.scheduled_exit Std.noInvent Heap.w1 (scheduled_total 𝔸) rfl (join_comm (join_emp g))

/-- Allocation, two fractional owners, acquire, read/write, release,
join, destruction and free. Includes the source effect judgment. -/
theorem protected_valid (m : Mode) :
    Concurrent.Valid (E := Std.eff 𝔸) (EffSem.std Std.equivariant Std.noInvent Heap.w1 Std.localAct)
      (.reg m (.arr (Ty.base Std.SBase.val)
        ((obsA (Std.thr 𝔸) [Ty.base Std.SBase.val] ⊤ ∅).star Std.post2) Fx.one)
        Std.prog2 (obsA (Std.thr 𝔸) [] ⊤ ∅) Std.eff2) :=
  Concurrent.valid_std Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.localAct Std.specs_valid
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Std.prog2_der (Ax := fun _ _ _ _ => False) m)

/-- In the scheduler with the unrestricted ghost machine. -/
theorem protected_total :
    Native.Runs (Std.model 𝔸).M.withSched .tot Std.run2 {emp} (Machine.plus (exitPostT Std.post2)) :=
  (Native.runs_iff ..).mpr Std.prog2_total

end Silmaril.SSA.SeparationInstitution.Dynamic
