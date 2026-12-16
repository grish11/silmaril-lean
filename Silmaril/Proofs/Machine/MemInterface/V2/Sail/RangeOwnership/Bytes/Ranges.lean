module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.SSA.RangeCSL (In)
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg

variable {Γ : Ctx sig} {l : Locations Γ} {γ : (model Nat).env Γ} {v : Nat → Byte} {d n x : Nat}

theorem split (l : Locations Γ) (v : Nat → Byte) (d n m k : Nat) :
    ((body l v d (n + m)).fml k).assn =
      ((body l v d n).fml k).assn.star ((body l v (d + n) m).fml k).assn := by
  induction m with
  | zero => rw [Nat.add_zero, body, fml_emp_assn, star_emp]
  | succ m ih =>
    rw [Nat.add_succ, body, body, fml_star_assn _ _ k k k, fml_star_assn _ _ k k k,
      ih, star_assoc, Nat.add_assoc]

theorem keys : x ∈ (heap v d n).dom ↔ In d n x := by
  induction n with
  | zero => simp [heap, Heap.empty, In]
  | succ n ih =>
    rw [heap, Heap.set_dom, Finset.mem_insert, ih]
    unfold In
    omega

theorem lookup (v : Nat → Byte) (d n x : Nat) :
    (heap v d n).val x = if In d n x then some (SchedulerRA.value (v x)) else none := by
  induction n with
  | zero => simp [heap, Heap.empty, In]
  | succ n ih =>
    rw [heap, Heap.set_val, ih]
    by_cases h : x = d + n
    · subst x; simp [In]
    · have eq : In d (n + 1) x ↔ In d n x := by unfold In; omega
      simp [h, eq]

theorem meaning (located : Resolved l γ d n) (p : Piece) :
    p ∈ ((body l v d n).at γ).sem ↔ p = statePart (heap v d n) := by
  induction n generalizing p with
  | zero => exact Body.mem_sem_emp
  | succ n ih =>
    have prev : Resolved l γ d n := fun x hx => located x (by unfold In at *; omega)
    have last := located (d + n) (by unfold In; omega)
    change p ∈ (Body.star ((body l v d n).at γ) (.pt ((model Nat).val (l (d + n)) γ)
      ((model Nat).val (numT (v (d + n)).toNat) γ))).sem ↔ _
    rw [last, val_numT, Body.mem_sem_star]
    let b := SchedulerRA.value (v (d + n))
    have free : d + n ∉ (heap v d n).dom := by rw [keys]; unfold In; omega
    let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
    let _ : SepAlg (Tok Nat (Fml Nat)) := (inferInstance : NomSepAlg Nat (Tok Nat (Fml Nat))).toSepAlg
    have joined : Join (statePart (heap v d n)) (statePart (Heap.single (d + n) b))
        (statePart (heap v d (n + 1))) := ⟨Heap.join_single free b, join_emp _⟩
    constructor
    · rintro ⟨h, j, hh, hj, both⟩
      rw [(ih prev h).mp hh, Body.mem_sem_pt.mp hj] at both
      exact join_func both joined
    · rintro rfl
      exact ⟨_, _, (ih prev _).mpr rfl, Body.mem_sem_pt.mpr rfl, joined⟩

theorem permission {X : Type} {s : RAModelBridge.Parts Nat X} {g p : Piece} {o : MixedScheduler.Rights}
    {i : Pool.Slot Nat} {t : RAModelBridge.Owner Nat} (acc : Accounts s g o) (who : RAModelBridge.owner i = some t)
    (located : Resolved l γ d n) (has : p ∈ ((body l v d n).at γ).sem) (part : Sub p.1 (s.part g i).1)
    (inside : In d n x) : o x = channel t := by
  obtain ⟨r, j⟩ := part
  rw [(meaning located _).mp has] at j
  exact acc i t who x (mem_dom_left (join_comm j) (keys.mpr inside))

theorem singleton (l : Locations Γ) (v : Nat → Byte) (d k : Nat) :
    ((body l v d 1).fml k).assn =
      ((BodyIn.pt (𝔸 := Nat) (l d) (numT (v d).toNat)).fml k).assn := by
  rw [body, body, Nat.add_zero, fml_star_assn _ _ k k k, fml_emp_assn, emp_star]

theorem whole (v : Nat → Byte) (d n x : Nat) :
    (heap v d n).val x = ((Silmaril.SSA.RangeCSL.slice Silmaril.SSA.RangeCSL.whole d n v).get x).map
      (fun b => SchedulerRA.value b.fml) := by
  rw [lookup]
  by_cases h : In d n x <;> simp [Silmaril.SSA.RangeCSL.slice, Silmaril.SSA.RangeCSL.byte, h]

theorem nonalias {v' : Nat → Byte} {d' n' : Nat} {w : Heap Nat}
    (hj : Join (heap v d n) (heap v' d' n') w) :
    n = 0 ∨ n' = 0 ∨ d + n ≤ d' ∨ d' + n' ≤ d := by
  by_contra bad
  have lo : In d n (max d d') := by unfold In; omega
  have hi : In d' n' (max d d') := by unfold In; omega
  exact Heap.not_mem_right hj (keys.mpr lo) (keys.mpr hi)

theorem adjacent (v : Nat → Byte) (d n m : Nat) :
    Join (heap v d n) (heap v (d + n) m) (heap v d (n + m)) := by
  induction m with
  | zero => exact join_emp _
  | succ m ih =>
    have absent : d + n + m ∉ (heap v d n).dom := by rw [keys]; unfold In; omega
    change Join (heap v d n) ((heap v (d + n) m).set _ _)
      ((heap v d (n + m)).set (d + (n + m)) (SchedulerRA.value (v (d + (n + m)))))
    rw [← Nat.add_assoc d n m]
    exact join_comm (Heap.join_set (join_comm ih) absent _)

theorem store_frame {f w : Heap Nat} (j : Join (heap v d n) f w)
    (hx : In d n x) (b : Byte) :
    (model Nat).Mt.ActStep (writeA x (SchedulerRA.value b)) w ∅ .unit (w.set x (SchedulerRA.value b)) ∧
      Join (heap (Function.update v x b) d n) f (w.set x (SchedulerRA.value b)) := by
  have here := keys (v := v) |>.mpr hx
  have eq : heap (Function.update v x b) d n = (heap v d n).set x (SchedulerRA.value b) := by
    apply Heap.ext_val
    funext y
    rw [lookup, Heap.set_val, lookup]
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  refine ⟨?_, by rw [eq]; exact Heap.join_set j (Heap.not_mem_right j here) _⟩
  exact ⟨_, (mt_step .write (x, SchedulerRA.value b) w).trans
    ((Std.step_write _ _ _).trans (ite_eq_left (mem_dom_left j here))),
    Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Proofs
