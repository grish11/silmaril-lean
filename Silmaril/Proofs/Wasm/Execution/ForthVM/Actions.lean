module

public import Silmaril.Wasm.Execution.ForthVM.Defs

/-! Relate dispatch leaves to a single step of the original Forth machine. -/

public section
namespace Silmaril.Wasm.Execution.ForthVM.Proofs

open Silmaril.Calculi

theorem action_zero (st : Stack) : action 0 st = .answer (encode (some (.ok st.cells))) := by
  cases st <;> rfl

theorem action_word (c : Cell) (st : Stack) (tail : Code) (hc : c ≠ 0) :
    let mv := machine.step ⟨word (digit c) :: tail, st.cells, []⟩
    match action c st with
    | .next t => mv = .more ⟨tail, t.cells, []⟩
    | .external => digit c = 7 ∧ mv = .halt (.error .unknown)
    | .answer v =>
      (v = -2 ∧ mv = .halt (.error .underflow)) ∨
      (v = -3 ∧ ∃ q, mv = .more q ∧ 2 < q.stack.length) := by
  simp only [action, dispatch, Dispatch.select, Operand.read, hc, ↓reduceIte, word]
  by_cases h : digit c = 0 ∨ digit c = 1 ∨ digit c = 2 ∨ digit c = 3 ∨
      digit c = 4 ∨ digit c = 5 ∨ digit c = 6 ∨ digit c = 7
  · rcases h with h | h | h | h | h | h | h | h <;> cases st <;>
      simp [h, Stack.cells, Stack.depth, Stack.top, Stack.second, machine,
        Forth.Machine.step, applyPrim, Forth.StackOp.apply]
  · simp only [not_or] at h
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ↓reduceIte]
    cases st <;> simp [Stack.cells, Stack.depth, Stack.top, Forth.Machine.step]

theorem remaining_lt {c : Cell} {n : Nat} (h : c.toNat < 16 ^ (n + 1)) :
    (remaining c).toNat < 16 ^ n := by
  rw [Nat.pow_succ] at h
  unfold remaining
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem action_external_iff (c : Cell) (st : Stack) :
    action c st = .external ↔ digit c = 7 := by
  by_cases hc : c = 0
  · subst c
    rw [action_zero]
    simp [digit]
  constructor
  · intro ha
    have h := action_word c st [] hc
    rw [ha] at h
    exact h.1
  · intro hd
    simp only [action, dispatch, Dispatch.select, Operand.read, hc, ↓reduceIte, hd]
    rfl

private theorem small (st : Stack) : st.cells.length ≤ 2 := by
  cases st <;> simp [Stack.cells]

private theorem too_large (is : Code) {xs : List Cell} (h : 2 < xs.length) :
    bounded is xs = none := by
  cases is <;> simp [bounded, Nat.not_le_of_gt h]

theorem action_correct (n : Nat) (c : Cell) (st : Stack) :
    encode (bounded (unpack (n + 1) c) st.cells) =
      match action c st with
      | .answer v => v
      | .next t => encode (bounded (unpack n (remaining c)) t.cells)
      | .external => -1 := by
  by_cases hc : c = 0
  · subst c
    rw [action_zero, unpack, ite_eq_left rfl, bounded, ite_eq_left (small st)]
  · have h := action_word c st (unpack n (remaining c)) hc
    rw [unpack, ite_eq_right hc, bounded, ite_eq_left (small st)]
    cases ha : action c st <;> rw [ha] at h
    case next t => rw [h]
    case external => rw [h.2]; rfl
    case answer v =>
      rcases h with ⟨rfl, halt⟩ | ⟨rfl, q, more, large⟩
      · rw [halt]; rfl
      · simp only [more, too_large _ large]; rfl

end Silmaril.Wasm.Execution.ForthVM.Proofs
