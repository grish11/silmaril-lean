module

public import Silmaril.SSA.SeparationInstitution.Native.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Native

open CategoryTheory Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Native
open _root_.SSA (SepAlg)

variable {G W X N : Type} [SepAlg W]

theorem sep_star (p q : Set W) : (resource W).sep p q = SepAlg.star p q := by
  apply Set.ext
  intro w
  constructor
  · rintro ⟨a, b, j, hp, hq⟩
    exact ⟨a, b, hp, hq, j⟩
  · rintro ⟨a, b, hp, hq, j⟩
    exact ⟨a, b, j, hp, hq⟩

theorem linked_satisfaction (J : Meaning G W X N) {A B : Link G W X N}
    (f : A ⟶ B) (g : Discrete G) (s : Sentence A.left) :
    (room J B).Sat g (s.map f.left) ↔ (room J A).Sat g s := by
  change (s.map f.left).Satisfies (reduct B.hom (model J g.as)) ↔
    s.Satisfies (reduct A.hom (model J g.as))
  rw [Sentence.satisfaction, ← reduct_comp, Over.w]

end Silmaril.Proofs.SSA.SeparationInstitution.Native
