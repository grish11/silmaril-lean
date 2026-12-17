module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Evaluation

/-! Updates of the hidden held bit commute at distinct lock names. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {X : Type} (a b : 𝔸) (s : State 𝔸) {k : Cmd 𝔸 X}

private theorem toggle_then (d : Bool) (h : wait k = k) :
    seq (toggle a d) (fun _ => k) s =
      if s.2.val a = some (flag (!d)) then k (s.1, s.2.set a (flag d)) else signal s := by
  by_cases v : s.2.val a = some (flag (!d))
  · have e : toggle a d s = pureC () (s.1, s.2.set a (flag d)) := by
      rw [toggle, ite_eq_left v]
      ext
      · simp [run, wr, act, Heap.mem_dom_of_eq_some v, pureC, keep]
      · rfl
    rw [ite_eq_left v, seq, e]
    exact congrFun h _
  · rw [ite_eq_right v, seq, toggle, ite_eq_right v]
    exact congrFun (signal_seq (fun _ => k)) s

theorem roundtrip (h : wait k = k) (v : s.2.val a = some (flag false)) :
    seq (toggle a true) (fun _ => seq (toggle a false) (fun _ => k)) s = k s := by
  rw [toggle_then _ _ _ (by rw [wait_seq, wait_toggle]), toggle_then _ _ _ h]
  simp [v, Heap.set_val, set_set, set_eq_self v]

theorem two_locks (h : wait k = k) :
    seq (toggle a true) (fun _ => seq (toggle b true) (fun _ => k)) s =
      seq (toggle b true) (fun _ => seq (toggle a true) (fun _ => k)) s := by
  by_cases e : a = b
  · subst b; rfl
  have p (x : 𝔸) : wait (seq (toggle x true) fun _ => k) = seq (toggle x true) fun _ => k := by
    rw [wait_seq, wait_toggle]
  rw [toggle_then _ _ _ (p _), toggle_then _ _ _ (p _), toggle_then _ _ _ h, toggle_then _ _ _ h]
  simp only [Bool.not_true, Heap.set_val, e, Ne.symm e, ↓reduceIte, Heap.set_comm _ e]
  by_cases i : s.2.val a = some (flag false) <;>
    by_cases j : s.2.val b = some (flag false) <;> simp [i, j, signal]

end SSA.HeapTest.Locks
