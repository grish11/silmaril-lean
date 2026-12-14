module

public import Silmaril.Logic.Institution.SentenceClosure.Basic
public import Silmaril.Logic.Fragments.SentenceClosure.Finite
public import Mathlib.Order.Antisymmetrization

/-!
# Semantic unit and associativity laws

Evaluation alone proves the laws at every valuation. Restricting to the
valuations of a room gives mutual entailment and equality in the
antisymmetrization of its sentence preorder. This local equivalence need
not survive arbitrary substitution. A fixed room supplies no quotient
functor on arbitrary atom types, and no quotient monad is asserted.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure

universe w z m₁ m₂

variable (R : Room.{w,m₁,m₂}) (p q : R.Sen)

theorem sameSat_iff_entails :
    (∀ M, R.Sat M p ↔ R.Sat M q) ↔ R.Entails {p} q ∧ R.Entails {q} p := by
  rw [← le_iff_entails, ← le_iff_entails]
  exact ⟨fun h => ⟨fun M => (h M).mp, fun M => (h M).mpr⟩, fun h M => ⟨h.1 M, h.2 M⟩⟩

theorem sameSat_iff_quotient_eq :
    letI := sentencePreorder R
    (∀ M, R.Sat M p ↔ R.Sat M q) ↔
      toAntisymmetrization (· ≤ ·) p = toAntisymmetrization (· ≤ ·) q := by
  let _ := sentencePreorder R
  rw [toAntisymmetrization_eq, AntisymmRel, le_iff_entails, le_iff_entails]
  exact sameSat_iff_entails R p q

/-- Specialize any valuation law to the models of a room. -/
theorem Syntax.mutual_entails_of_eval_iff (F : Syntax.{w,z}) (R : Room.{w,m₁,m₂})
    {a b : F.Form R.Sen} (h : ∀ V, F.eval V a ↔ F.eval V b) :
    (F.room R).Entails {a} b ∧ (F.room R).Entails {b} a :=
  (sameSat_iff_entails (F.room R) a b).mp fun M => h (R.Sat M)

namespace Comparison

variable {F G : Syntax.{w,w}} {A : Type w}

/-- Translating the inner layer leaves the outer evaluation unchanged. -/
theorem eval_map_translate (c : Comparison F G) (H : Syntax.{w,z}) (V : A → Prop)
    (p : H.Form (F.Form A)) :
    H.eval (G.eval V) (H.map c.translate p) ↔ H.eval (F.eval V) p := by
  rw [H.satisfaction, show G.eval V ∘ c.translate = F.eval V from
    funext fun a => propext (c.satisfaction V a)]

variable (μ : Comparison (F.comp F) F) (η : Comparison (ofFragment Fragments.base) F)

/-- Wrap the whole formula in one atom, then flatten. -/
theorem eval_left_unit (p : F.Form A) (V : A → Prop) :
    F.eval V (μ.translate (η.translate p)) ↔ F.eval V p :=
  (μ.satisfaction V _).trans (η.satisfaction (F.eval V) p)

/-- Wrap each atom separately, then flatten. -/
theorem eval_right_unit (p : F.Form A) (V : A → Prop) :
    F.eval V (μ.translate (F.map η.translate p)) ↔ F.eval V p :=
  (μ.satisfaction V _).trans (η.eval_map_translate F V p)

/-- Both orders of flattening evaluate the three layers in succession. -/
theorem eval_assoc (p : F.Form (F.Form (F.Form A))) (V : A → Prop) :
    F.eval V (μ.translate (F.map μ.translate p)) ↔ F.eval V (μ.translate (μ.translate p)) :=
  ((μ.satisfaction V _).trans (μ.eval_map_translate F V p)).trans
    ((μ.satisfaction V _).trans (μ.satisfaction (F.eval V) p)).symm

/-- Transport the two operations by normalizing atoms and by realizing both layers
before flattening and normalizing. Neither round trip needs to be an identity. -/
def transport (η : Comparison (ofFragment Fragments.base) F) (μ : Comparison (F.comp F) F)
    (realize : Comparison G F) (normalize : Comparison F G) :
    Comparison (ofFragment Fragments.base) G × Comparison (G.comp G) G :=
  let fragment (H : Syntax.{w,w}) : Fragments.Fragment :=
    ⟨H.Form, H.map, H.eval, H.map_id, H.map_comp, H.satisfaction⟩
  let translation {H K : Syntax.{w,w}} (c : Comparison H K) :
      Fragments.Translation (fragment H) (fragment K) :=
    ⟨c.translate, c.natural, c.satisfaction⟩
  let r := translation realize
  let n := translation normalize
  ⟨ofTranslation ((translation η).comp n),
    ofTranslation (((r.nest r).comp (translation μ)).comp n)⟩

end Comparison
end Silmaril.Logic.Institution.SentenceClosure
