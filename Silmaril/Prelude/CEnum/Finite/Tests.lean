module

import Silmaril.Prelude.CEnum.Examples
import Silmaril.Prelude.CEnum.Derive

/-! Linux negative errno results, aliases and reordered closed vocabularies. -/

namespace Silmaril.CEnum.FiniteTests
open Examples

@[c_enum Int32 (again = -11, ok = 0, interrupted = -4)]
private inductive Status where | ok | interrupted | again

@[c_enum Int8 (retry = -11, success = 0, intr = -4)]
inductive Compact where | retry | success | intr

example : declaredCodes Status = [0, -4, -11] := by decide +kernel
theorem statusCodes : sortedCodes Status = [-11, -4, 0] :=
  sortedCodes_eq_of_perm _ (by decide) (by decide +kernel)
theorem compactCodes : sortedCodes Compact = [-11, -4, 0] :=
  sortedCodes_eq_of_perm _ (by decide) (by decide +kernel)

theorem same : sortedCodes Status = sortedCodes Compact := statusCodes.trans compactCodes.symm

example : rename same Status.again = Compact.retry := by
  apply intCode_injective
  exact intCode_rename same Status.again
example (x : Status) : rename same.symm (rename same x) = x := rename_back _ _
example : variant Status.again ≠ variant Compact.retry := by decide +kernel
example : nameAt Status (variant Status.again) ≠ nameAt Compact (variant Compact.retry) :=
  by decide +kernel
example : Code Status = Int32 ∧ Code Compact = Int8 := ⟨rfl, rfl⟩
example : decodeInt? Compact (-11) = some Compact.retry := rfl
example : decodeInt? Compact 245 = none := rfl
example : indexInt? Status (-4) = some (1 : Fin 3) := rfl
example : indexInt? Status 1 = none := rfl
example : indexInt? Wide 18446744073709551615 = some (0 : Fin 1) := rfl
example : indexInt? Wide (-1) = none := rfl
example : fromIndex Status (2 : Fin 3) = valueAt Status (2 : Fin 3) := fromIndex_eq_valueAt _

-- Linux gives EWOULDBLOCK and EAGAIN the same number. An alias source
-- can project to a closed tag without being bijective itself.
inductive Alias where | ok | interrupted | again | wouldBlock

def canonical : Alias → Status
  | .ok => .ok
  | .interrupted => .interrupted
  | .again | .wouldBlock => .again

instance : CEnum Alias := pullback Status.instCEnum canonical
instance : Ordinal Alias := Ordinal.pullback canonical

example : intCode Alias.wouldBlock = intCode Alias.again := rfl
example : sortedCodes Alias = sortedCodes Status := rfl
example : ¬Nonempty (Finite Alias) := by
  rintro ⟨h⟩
  have e := (h.restore_project Alias.again).symm.trans (h.restore_project Alias.wouldBlock)
  cases e

#check_failure (inferInstance : Finite Alias)
#check_failure (inferInstance : Finite (Step Empty))
#check_failure (inferInstance : Finite (Open Wide))
#check_failure (inferInstance : Finite (CFlags.Set OpenFlag))
#check_failure Step.VariantTag
#check_failure Step.VariantFamily

example : Status.VariantTag := .interrupted
example : Status.VariantFamily = Variants Status := rfl
example : Step.Tag.VariantTag := .row
example : Finite Step.Tag := inferInstance
example : Finite (Closed (Step Empty)) := inferInstance
example : (fromIndex (Closed (Step Empty)) (0 : Fin 2)).val = (100 : Int32) := rfl

end Silmaril.CEnum.FiniteTests
