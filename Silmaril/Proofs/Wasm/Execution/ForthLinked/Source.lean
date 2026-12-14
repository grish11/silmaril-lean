module

public import Silmaril.Wasm.Execution.ForthLinked.Spec
import Silmaril.Wasm.Execution.ForthVM.Thms

/-! The shared dispatch implements one abstract Forth instruction. -/

public section
namespace Silmaril.Wasm.Execution.ForthLinked.Proofs

open ForthVM (Cell Stack action remaining encode bounded unpack)

private theorem accept_stack (st : Stack) : accept st.cells = .next st := by
  cases st <;> rfl

private theorem overflow {xs : List Cell} (h : 2 < xs.length) : accept xs = .answer (-3) := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp_all [accept]

theorem action_eq (c : Cell) (st : Stack) : action c st = instruction c st := by
  by_cases hc : c = 0
  · subst c
    exact ForthVM.action_zero st
  rw [instruction, ite_eq_right hc]
  by_cases hd : ForthVM.digit c = 7
  · rw [ite_eq_left hd]
    exact (ForthVM.action_external_iff c st).mpr hd
  rw [ite_eq_right hd]
  have h := ForthVM.action_word c st [] hc
  cases ha : action c st <;> rw [ha] at h
  case next t => rw [h]; exact (accept_stack t).symm
  case external => exact (hd h.1).elim
  case answer v =>
    rcases h with ⟨rfl, halt⟩ | ⟨rfl, q, more, large⟩
    · rw [halt]; rfl
    · rw [more]; exact (overflow large).symm

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {a : Nat}

private theorem closed_runs_aux (n : Nat) (c : Cell) (st : Stack) (hc : c.toNat < 16 ^ n)
    (ok : encode (bounded (unpack n c) st.cells) ≠ -1) :
    Runs P host a s c st s (.values [.i64 (encode (bounded (unpack n c) st.cells))]) := by
  induction n generalizing c st with
  | zero =>
    have : c = 0 := BitVec.eq_of_toNat_eq (by simpa using hc)
    subst c
    cases st <;> exact .answer rfl
  | succ n ih =>
    rw [ForthVM.action_correct, action_eq] at ok ⊢
    cases h : instruction c st <;> rw [h] at ok
    case external => exact (ok rfl).elim
    case answer => exact .answer h
    case next t => exact .next h (ih _ t (ForthVM.remaining_lt hc) ok)

theorem closed_runs (code input : Cell) (ok : ForthVM.spec code input ≠ -1) :
    Runs P host a s code (.one input) s (.values [.i64 (ForthVM.spec code input)]) :=
  closed_runs_aux 8 code (.one input) code.isLt ok

private theorem pure_runs_aux {word : Cell → Cell}
    (realizes : ∀ x, Steps P host (invoke s a [.i32 x]) ⟨s, {}, vals [.i32 (word x)]⟩)
    (n : Nat) (c : Cell) (st : Stack) (hc : c.toNat < 16 ^ n) :
    Runs P host a s c st s (.values [.i64 (pureRun word n c st)]) := by
  induction n generalizing c st with
  | zero =>
    have : c = 0 := BitVec.eq_of_toNat_eq (by simpa using hc)
    subst c
    exact .answer rfl
  | succ n ih =>
    rw [pureRun.eq_def]
    dsimp only
    have bound := ForthVM.remaining_lt hc
    cases h : instruction c st with
    | answer => exact .answer h
    | next t => exact .next h (ih _ t bound)
    | external =>
      cases st with
      | empty => exact .empty h
      | one x => exact .word (tail := none) h (realizes x) (ih _ _ bound)
      | two x y => exact .word (tail := some y) h (realizes x) (ih _ _ bound)

theorem pure_runs {word : Cell → Cell}
    (realizes : ∀ x, Steps P host (invoke s a [.i32 x]) ⟨s, {}, vals [.i32 (word x)]⟩)
    (code input : Cell) :
    Runs P host a s code (.one input) s (.values [.i64 (pureSpec word code input)]) :=
  pure_runs_aux realizes 8 code (.one input) code.isLt

end Silmaril.Wasm.Execution.ForthLinked.Proofs
