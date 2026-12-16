module

public import Silmaril.SSA.UnconditionalConsequence.Quotient
import Silmaril.Proofs.SSA.UnconditionalConsequence.Sequencing

/-! # Cost comparison satisfies the indexed Freyd laws -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

universe u

def freyd : _root_.SSA.IndexedFreyd.{u} (Type u) where
  Hom := Hom
  reidx f := Hom.reidx f
  pure v := Hom.pure v
  bind := Hom.bind
  case := Hom.case
  abort := Hom.pure fun p => p.2.elim
  reidx_id f := Quotient.inductionOn f fun _ => rfl
  reidx_comp _ _ f := Quotient.inductionOn f fun _ => rfl
  reidx_pure _ _ := rfl
  pure_bind v g := by
    exact Quotient.inductionOn g fun g =>
      congrArg Hom.mk (Silmaril.Proofs.SSA.UnconditionalConsequence.pure_bind v g)
  bind_pure f := by
    exact Quotient.inductionOn f fun f =>
      congrArg Hom.mk (Silmaril.Proofs.SSA.UnconditionalConsequence.bind_pure f)
  bind_assoc f g h := by
    exact Quotient.inductionOn₃ f g h fun f g h =>
      congrArg Hom.mk (Silmaril.Proofs.SSA.UnconditionalConsequence.bind_assoc f g h)
  reidx_bind _ f g := Quotient.inductionOn₂ f g fun _ _ => rfl
  inl_case f g := Quotient.inductionOn₂ f g fun _ _ => rfl
  inr_case f g := Quotient.inductionOn₂ f g fun _ _ => rfl
  case_ext l r := by
    exact (Silmaril.Proofs.SSA.UnconditionalConsequence.case_eta _).symm.trans
      ((congrArg₂ Hom.case l r).trans (Silmaril.Proofs.SSA.UnconditionalConsequence.case_eta _))
  abort_ext f g := Quotient.inductionOn₂ f g fun _ _ =>
    congrArg Hom.mk (funext fun p => p.2.elim)

end Silmaril.SSA.UnconditionalConsequence
