module

public import Silmaril.SSA.UnconditionalConsequence.Quotient

/-! # Sequencing and finite sums in the quotient -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u
variable {D E A B C : Type u}

theorem pure_bind (v : D → A) (g : Cost (D × A) B) :
    Cost.bind (Cost.pure v) g = Cost.reidx (fun d => (d, v d)) g := by
  funext d b n
  simp [Cost.bind, Cost.pure, Cost.reidx]

theorem bind_pure (f : Cost D A) : Cost.bind f (Cost.pure Prod.snd) = f := by
  funext d a n
  simp [Cost.bind, Cost.pure]

theorem bind_assoc (f : Cost D A) (g : Cost (D × A) B) (h : Cost (D × B) C) :
    Cost.bind (Cost.bind f g) h =
      Cost.bind f (Cost.bind g (Cost.reidx (fun p => (p.1.1, p.2)) h)) := by
  funext d c n
  apply propext
  constructor
  · rintro ⟨b, _, k, ⟨a, i, j, r, s, rfl⟩, t, rfl⟩
    exact ⟨a, i, _, r, ⟨b, j, k, s, t, rfl⟩, Nat.add_assoc ..⟩
  · rintro ⟨a, i, _, r, ⟨b, j, k, s, t, rfl⟩, rfl⟩
    exact ⟨b, _, k, ⟨a, i, j, r, s, rfl⟩, t, (Nat.add_assoc ..).symm⟩

theorem case_eta (f : Hom (D × (A ⊕ B)) C) :
    Hom.case (Hom.reidx (fun p : D × A => (p.1, Sum.inl p.2)) f)
      (Hom.reidx (fun p : D × B => (p.1, Sum.inr p.2)) f) = f := by
  induction f using Quotient.inductionOn with | _ f =>
    apply congrArg Hom.mk
    funext ⟨d, c⟩; cases c <;> rfl

end Silmaril.Proofs.SSA.UnconditionalConsequence
