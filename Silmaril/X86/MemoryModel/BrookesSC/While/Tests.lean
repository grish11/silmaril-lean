module

import Silmaril.X86.MemoryModel.BrookesSC.While.Thms

/-! A fixed schedule on a single byte. The same stale reply that is possible
across a store gap is impossible in a contiguous completion. -/

namespace Silmaril.X86.MemoryModel.BrookesSC.While

open Silmaril.Semantics.Brookes

private def initial : Unit → UInt8 := fun _ => 0
private def written := Function.update initial () 1
private def put : Memory.Event Bool Unit UInt8 := .store false () 1
private def get (v : UInt8) : Memory.Event Bool Unit UInt8 := .load true () v

private theorem read_after_fence : (Word.eval scLetter [put, .fence false, get 1]).completes
    (storeOf initial) (storeOf written) () := by
  rw [← run_eq_some_iff_word_completes]
  simp [Memory.SC.run, put, get, written]

private theorem stale_reply_closed (final : Unit → UInt8) :
    ¬(Word.eval scLetter [put, get 0]).completes (storeOf initial) (storeOf final) () := by
  rw [← run_eq_some_iff_word_completes]
  simp [Memory.SC.run, put, get]

private theorem stale_reply_open : (Word.eval scLetter [put, get 0]).accepts
    [(storeOf initial, storeOf written), (storeOf initial, storeOf initial)] () := by
  apply (Semantics.Brookes.While.eval_effect_accepts_iff EventTrans (word := [put, get 0]) (by simp)).2
  refine ⟨_, ?_, .refl _⟩
  exact .cons (eventTrans_iff.2 ⟨_, .store .., rfl⟩)
    (.cons (eventTrans_iff.2 ⟨_, .load .., rfl⟩) .nil)

end Silmaril.X86.MemoryModel.BrookesSC.While
