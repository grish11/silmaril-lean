module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction
public import Silmaril.SSA.IndexedKrishnaswami.Institution

/-!
# Reconstruction for indexed presentations of Neel Krishnaswami's calculi

Use the existing mixed profiles and classes modulo identical binary expansion.
The model arrows are those of the groupoids over the expanded signatures.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage.Indexed

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.SSA.IndexedProducts (TermPresentation)
open _root_.SSA (Distributive Sig)
open _root_.SSA.Indexed (Dialect Profile institution expansion)

universe u v z
variable (d : Dialect) {L : Language.{1, 0, 0} Sig} (P : TermPresentation L)
  (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (F : Fragment.{v, v, u, z} L)

/-- Regard expansion on equivalence classes as a typed lowering. -/
def lower : Lowering P.language L where
  judgment := id
  term x := (P.split _).equiv x

/-- Identity on raw signatures and on classes of terms. The model
translation is the fully faithful inclusion into the image. -/
def toMonadic : Inst.CoHom ⟨_, institution d P (represented V F)⟩
    ⟨_, institution d P (F.monadicIsos V)⟩ where
  Φ := 𝟭 _
  ρ := Functor.whiskerLeft (expansion d) (KleisliImage.toMonadic V ((lower P).inherited F)).ρ

variable {V F} (h : Invariant V F)
include h

/-- The reverse model translation is the same reconstruction as in
the binary calculus, natural for every map of raw profiles. -/
noncomputable def fromMonadic : Inst.CoHom ⟨_, institution d P (F.monadicIsos V)⟩
    ⟨_, institution d P (represented V F)⟩ where
  Φ := 𝟭 _
  ρ := Functor.whiskerLeft (expansion d) (KleisliImage.fromMonadic (Invariant.inherited h (lower P))).ρ

variable {d} {S T : _root_.SSA.Indexed.Signature d}

theorem sat_realize (I : Categorical V (Profile.expand S))
    (r : Representation I.bg.toIndexedFreyd) (p : Sentence P.language (Profile.expand S)) :
    ((institution d P (F.monadicIsos V)).obj S).Sat (realize I r) p ↔
      ((institution d P (F.categoricalIsos V)).obj S).Sat I p :=
  KleisliImage.sat_realize (Invariant.inherited h (lower P)) I r p

/-- Test the translated equation in the reconstructed model, or test
the original equation in the categorical reduct. -/
theorem sat_map (f : S ⟶ T) (I : Image V (Profile.expand T))
    (p : Sentence P.language (Profile.expand S)) :
    ((institution d P (F.monadicIsos V)).obj T).Sat (recover I) (p.map ((expansion d).map f)) ↔
      ((institution d P (represented V F)).obj S).Sat (I.restrict ((expansion d).map f)) p :=
  (sat_recover (Invariant.inherited h (lower P)) I _).trans
    ((P.semantics (represented V F)).satisfaction ((expansion d).map f) I p)

theorem entails_iff (Γ : Set (Sentence P.language (Profile.expand S)))
    (p : Sentence P.language (Profile.expand S)) :
    ((institution d P (F.monadicIsos V)).obj S).Entails Γ p ↔
      ((institution d P (represented V F)).obj S).Entails Γ p :=
  KleisliImage.entails_iff (Invariant.inherited h (lower P)) Γ p

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage.Indexed
