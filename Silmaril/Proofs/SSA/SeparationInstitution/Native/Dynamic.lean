module

public import Silmaril.SSA.SeparationInstitution.Dynamic.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Dynamic

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Dynamic
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

private theorem exit_unit (n : WithTop ℕ) :
    Concurrent.Region .tot (finish 𝔸 n) (.app .stoup .unit) (obsA (Std.thr 𝔸) Γ n ∅) :=
  Concurrent.region_tot.mpr (CValidRegT.app (CValidLabT.stoup (finish 𝔸 n)) .unit)

private theorem make_lock (n : ℕ) {F : CAssn (Std.thr 𝔸) Γ}
    {L : LTyR (Std.thr 𝔸).parts Γ (.arr .unit)}
    {r : CTm (Std.thr 𝔸) (.base .lck :: Γ) (.arr .unit) .reg}
    (hr : Concurrent.Region .tot L.wk r
      ((lockA 1 one_pos (le_refl 1) (.var .z) (emptyFormula 𝔸 n).wk).star F.wk)) :
    Concurrent.Region .tot L (.newlock (emptyFormula 𝔸 n) r) F := by
  have h := Concurrent.newlock_tot Heap.w1 (fun _ => Std.thr_precise _) (fun _ => Std.thr_noHeld _) hr
  simpa only [emptyFormula, Std.fml_emp_assn, Std.emp_star] using h

theorem child_total :
    Concurrent.Region .tot (finish 𝔸 2) (child 𝔸) (obsA (Std.thr 𝔸) [] 2 ∅) := by
  unfold child
  apply make_lock 𝔸 0
  apply make_lock 𝔸 1
  apply Concurrent.destroy Heap.w1
  rw [Std.assn_wk, emptyFormula, Std.fml_emp_assn, Std.wk_emp, Std.emp_star, Std.wk_star,
    Std.cellA_wk]
  apply Concurrent.destroy Heap.w1
  rw [Std.assn_wk, Std.assn_wk, emptyFormula, Std.fml_emp_assn, Std.wk_emp, Std.wk_emp,
    Std.emp_star]
  exact exit_unit 𝔸 2

theorem program_total :
    Concurrent.Region .tot (finish 𝔸 ⊤) (program 𝔸) (obsA (Std.thr 𝔸) [] ⊤ ∅) := by
  unfold program
  rw [← Std.emp_star (obsA (Std.thr 𝔸) [] ⊤ ∅), ← Std.fml_emp_assn 2]
  apply Concurrent.fork_tot (φ := Fx.one) Heap.w1 (fun _ => Std.thr_precise _)
    (fun _ => Std.thr_noHeld _)
  · simp only [emptyFormula, Std.assn_wk, Std.fml_emp_assn, Std.wk_emp, Std.star_emp]
    exact child_total 𝔸
  · apply Concurrent.detach Heap.w1
    · intro γ p hp
      exact Std.Body.mem_sem_emp.mp hp
    · exact exit_unit 𝔸 ⊤

theorem scheduled_total :
    Native.Runs (Std.model 𝔸).Mt.withSched .tot (scheduled 𝔸) {emp}
      (Machine.plus (exitPostT (Assn.emp : CAssn (Std.thr 𝔸) [.unit]))) := by
  apply Concurrent.run_total (φ := Fx.one) (P := obsA (Std.thr 𝔸) [] ⊤ ∅) Std.equivariant Heap.w1
  · rintro _ rfl
    exact ⟨rfl, rfl⟩
  · rw [Std.star_emp]
    exact program_total 𝔸

end Silmaril.Proofs.SSA.SeparationInstitution.Dynamic
