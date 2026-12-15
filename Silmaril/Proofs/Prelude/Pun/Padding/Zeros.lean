module

public import Silmaril.Prelude.Pun.Padding.Defs

namespace Silmaril.Proofs.Prelude.Pun.Padding
open Silmaril.Pun LayoutRep

variable {T : Type _} {g : T → Layout} {m : Model T g}

public theorem clear_eq {x : WithZeros m} {b : ByteArray}
    (h : (WithZeros.model m).valid x b) : clear (m.mask x.value) b = b := by
  apply agree_all (clear_size _ _).symm
  intro i hi _
  rw [clear_size] at hi
  rw [clear, fill_at _ _ _ hi]
  cases hm : m.mask x.value i
  · let j : Slot m x.value := ⟨i, (m.size_eq h.1 ▸ hi), hm⟩
    exact ((h.2 j).trans (congrArg some (x.zero j))).symm
  · rfl

end Silmaril.Proofs.Prelude.Pun.Padding
