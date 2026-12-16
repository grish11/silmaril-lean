module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Fill.Proofs

open Silmaril.MLIR.MemRef (Word Buffer)
open Ordered.Examples (args inputs)

variable {n : Nat} (w : Word) (i : Fin n) (s : Buffer n)

private theorem latch (fail : Fin n → Bool) :
    (model n fail).step .latch (inputs w i).1 s =
      if fail i then .error i s else
        .ok (.cons ⟨if i.val = 0 then 0 else 1⟩ (inputs w (previous i)).1) s :=
  rfl

theorem tick_eq (fail : Fin n → Bool) :
    tick (model n fail) (body n) (start w i s) =
      if fail i then .inl (.inl (i, put w i s))
      else if i.val = 0 then .inl (.inr (start w (previous i) (put w i s)))
      else .inr (start w (previous i) (put w i s)) := by
  unfold tick Ordered.run body
  simp only [execute]
  change turn (deterministic (model n fail)) (encode (EStateM.bind ((model n fail).step .latch (inputs w i).1)
    _ (put w i s))) = _
  unfold EStateM.bind
  erw [latch]
  by_cases hf : fail i
  · simp only [hf, ↓reduceIte]; rfl
  · by_cases hz : i.val = 0 <;> simp only [ite_eq_right hf, hz, ↓reduceIte] <;> rfl

private theorem filled_zero (s : Buffer (n + 1)) : filled w 0 s = put w 0 s := by
  unfold filled put
  apply congrArg Buffer.mk
  funext j
  by_cases h : j = 0
  · subst j; simp
  · simp [h]

private theorem filled_step :
    filled w (previous i) (put w i s) = filled w i s := by
  unfold filled put
  apply congrArg Buffer.mk
  funext j
  change (if j.val ≤ i.val - 1 then w else Function.update s.cell i w j) =
    if j.val ≤ i.val then w else s.cell j
  by_cases e : j = i
  · subst j; simp
  · have e' : j.val ≠ i.val := fun e' => e (Fin.ext e')
    rw [Function.update_of_ne e]
    split <;> split <;> first | rfl | omega

theorem drive_fill (i : Fin (n + 1)) (s : Buffer (n + 1)) :
    drive (tick (clean _) (body _)) (i.val + 1) (start w i s) =
      .inl (.inr (start w 0 (filled w i s))) := by
  induction i using (measure Fin.val).wf.induction generalizing s with
  | h i ih =>
    rw [drive]
    erw [tick_eq w i s (fun _ => false)]
    by_cases hz : i.val = 0
    · have hi : i = 0 := Fin.ext hz
      subst i
      rw [filled_zero]
      rfl
    · have lt : (previous i).val < i.val := by simp only [previous]; omega
      have hp := ih (previous i) lt (put w i s)
      rw [filled_step w i s, show (previous i).val + 1 = i.val by simp only [previous]; omega] at hp
      simp only [Bool.false_eq_true, hz, ↓reduceIte]
      exact hp

end Silmaril.MLIRSSA.Ordered.Loops.Fill.Proofs
