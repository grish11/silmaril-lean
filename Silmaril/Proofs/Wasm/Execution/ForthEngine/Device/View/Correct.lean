module

public import Silmaril.Wasm.Execution.ForthEngine.Device.View.Defs
import Silmaril.Wasm.Execution.ForthEngine.Device.Thms
import Silmaril.Wasm.Logic.Memory.Thms

/-! # Reading the independent cell state back from a live provider -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.View.Proofs

open Core

variable {H : Type} {n base addr : Nat} {s : Store H} {d : State}

theorem view_live (live : Live n base addr s d) {i : Cell} (hi : i.toNat < n) :
    view n addr s i = d i := by
  obtain ⟨mi, hm, rep⟩ := live.memory
  simp only [view, hi, ↓reduceIte, hm, rep.load hi, Option.getD_some]

theorem view_eq (live : Live n base addr s d) (outside : ∀ i, n ≤ i.toNat → d i = 0) :
    view n addr s = d := by
  funext i
  by_cases hi : i.toNat < n
  · exact view_live live hi
  · simp only [view, hi, ↓reduceIte, outside i (Nat.le_of_not_gt hi)]

/-- Once the size is known, every legal index has a load irrespective of the bytes. -/
theorem invariant_iff :
    invariant n base addr s ↔
      Installed n s base addr ∧ valid n ∧ ∃ mi, s.mems[addr]? = some mi ∧
        mi.type.address = .i32 ∧ mi.bytes.size = pages n * 65536 := by
  constructor
  · rintro ⟨inst, mi, hm, rep⟩
    exact ⟨inst, rep.valid, mi, hm, rep.mem32, rep.size⟩
  · rintro ⟨inst, hn, mi, hm, ha, hl⟩
    refine ⟨inst, mi, hm, hn, ha, hl, ?_⟩
    intro i hi
    have hb : i.toNat * 4 + 4 ≤ mi.bytes.size := by rw [hl]; exact Memory.fits hi
    simp only [view, hi, ↓reduceIte, hm, Logic.Core.load_eq hb, Option.getD_some]

theorem view_post (hi : invariant n base addr s) (q : Call) :
    view n addr (post n addr s q) = (step n (view n addr s) q).1 := by
  apply view_eq (post_live hi q)
  intro j hj
  have hz : view n addr s j = 0 := by simp [view, Nat.not_lt_of_ge hj]
  cases q with
  | fetch i => simp only [step]; split <;> exact hz
  | store v i =>
    by_cases hb : i.toNat < n
    · have ne : j ≠ i := by intro he; subst i; omega
      simp [step, hb, State.put, ne, hz]
    · simp [step, hb, hz]

end Silmaril.Wasm.Execution.ForthEngine.Device.View.Proofs
