module

public import Silmaril.SSA.NominalResumptions.Sums

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel
variable {A : Type} [DecidableEq A] (Fml X Y : NomSet A)

def retHead : X ⟶ (heads Fml X).obj Y where
  toFun x := ⟨.ret x, by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) x
    exact ⟨s, fun π hp => congrArg RawHead.ret (hs π hp)⟩⟩
  map_smul _ _ := Subtype.ext rfl
  map_fp _ := rfl

/-- Insert an operation into the polynomial with returns. -/
def widen : RawHead A Fml (empty A) Y → RawHead A Fml X Y
  | .ret e => e.elim
  | .op k a r => .op k a r

theorem widen_eqv (π : FinPerm A) (z : RawHead A Fml (empty A) Y) :
    widen Fml X Y (π • z) = π • widen Fml X Y z := by
  cases z with
  | ret e => exact e.elim
  | op _ _ _ => rfl

def opHead : (nodes Fml).obj Y ⟶ (heads Fml X).obj Y where
  toFun z := ⟨widen Fml X Y z.val, by
    obtain ⟨s, hs⟩ := z.property
    exact ⟨s, fun π hp => (widen_eqv Fml X Y π z.val).symm.trans (congrArg _ (hs π hp))⟩⟩
  map_smul π z := Subtype.ext (widen_eqv Fml X Y π z.val)
  map_fp _ := rfl

def joinHeads : sum X ((nodes Fml).obj Y) ⟶ (heads Fml X).obj Y :=
  split (retHead Fml X Y) (opHead Fml X Y)

end Silmaril.SSA.NominalResumptions
