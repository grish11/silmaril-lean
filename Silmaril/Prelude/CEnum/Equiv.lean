module

public import Silmaril.Prelude.CEnum.Thms
public import Mathlib.Logic.Equiv.Defs

/-! Optional Mathlib equivalences. The executable interfaces are independent of Mathlib. -/

@[expose] public section
namespace Silmaril

universe u

def CEnum.tagEquiv (T : Type u) [CEnum T] : Tag T ≃ Closed T where
  toFun := toClosed
  invFun := ofClosed
  left_inv := ofClosed_toClosed
  right_inv := toClosed_ofClosed

def CEnum.openEquiv (T : Type u) [CEnum T] : Open T ≃ Code T where
  toFun := Open.raw
  invFun := Open.mk
  left_inv _ := rfl
  right_inv _ := rfl

def CFlags.Set.wordEquiv (T : Type u) [CEnum T] [CFlags T] : Set T ≃ CEnum.Code T where
  toFun := toInt
  invFun := ofInt
  left_inv := ofInt_toInt
  right_inv := toInt_ofInt

end Silmaril
