module

public import Silmaril.Logic.WhileInstitution.Pomsets.Defs
public import Silmaril.Logic.Pomset.Thms
import Silmaril.Proofs.Logic.WhileInstitution.Pomsets.Transport

/-! # Comparing raw languages up to label-preserving order isomorphism -/

public section

namespace Silmaril.Logic.WhileInstitution.Pomsets

open Semantics
open Institution.Observational (Sentence)

universe u v w
variable {P : Type*} {L : Type v} {K : Type w}

/-- Observations are exactly the positive tests entailed by the raw outcomes. -/
theorem mem_observe_iff (D : P → Set (Pomset.{u} L)) (p : P) (R : Pomset.{u} L) :
    R ∈ observe D p ↔ (Pomset.institution.room L).Entails (D p) R :=
  (Pomset.entails_iff (D p) R).symm

/-- Each raw implementation outcome needs an isomorphic specification witness. -/
theorem holds_le_iff (D : P → Set (Pomset.{u} L)) (p q : P) :
    Sentence.Holds (observe D) (.le p q) ↔
      ∀ R ∈ D p, ∃ T ∈ D q, Nonempty (Pomset.Iso T R) :=
  Pomset.generate_le_iff (D p) (Pomset.generate (D q))

/-- Equality requires witnesses in both directions. -/
theorem holds_eq_iff (D : P → Set (Pomset.{u} L)) (p q : P) :
    Sentence.Holds (observe D) (.eq p q) ↔
      (∀ R ∈ D p, ∃ T ∈ D q, Nonempty (Pomset.Iso T R)) ∧
      (∀ T ∈ D q, ∃ R ∈ D p, Nonempty (Pomset.Iso R T)) :=
  le_antisymm_iff.trans (and_congr (holds_le_iff D p q) (holds_le_iff D q p))

/-- Either comparison of raw languages suffices for the observed comparison. -/
theorem holds_of_raw (D : P → Set (Pomset.{u} L)) (φ : Sentence P) :
    Sentence.Holds D φ → Sentence.Holds (observe D) φ :=
  Proofs.Logic.WhileInstitution.Pomsets.holds_of_raw D φ

/-- For an assignment of closed behaviours, observing changes neither comparison. -/
theorem observe_closed (B : P → Pomset.Behaviour.{u} L) :
    observe (fun p => (B p).val) = fun p => (B p).val :=
  funext fun p => Set.Subset.antisymm
    ((Pomset.generate_le_iff _ (B p)).mpr le_rfl)
    ((Pomset.generate_le_iff _ _).mp le_rfl)

/-- Closing after raw relabelling agrees with the pomset institution's direct image. -/
theorem observe_relabel (f : L → K) (D : P → Set (Pomset.{u} L)) (p : P) :
    observe (relabel f D) p = (Pomset.image f (Pomset.generate (D p))).val :=
  Proofs.Logic.WhileInstitution.Pomsets.observe_relabel f D p

/-- All label maps preserve both comparisons. -/
theorem holds_relabel (f : L → K) (D : P → Set (Pomset.{u} L)) (φ : Sentence P) :
    Sentence.Holds (observe D) φ → Sentence.Holds (observe (relabel f D)) φ :=
  Proofs.Logic.WhileInstitution.Pomsets.holds_relabel f D φ

/-- An injective label map also reflects both comparisons in the chosen model. -/
theorem holds_relabel_iff (f : L → K) (hf : Function.Injective f)
    (D : P → Set (Pomset.{u} L)) (φ : Sentence P) :
    Sentence.Holds (observe (relabel f D)) φ ↔ Sentence.Holds (observe D) φ :=
  Proofs.Logic.WhileInstitution.Pomsets.holds_relabel_iff f hf D φ

/-- Any collision equates two singleton outcomes for which even inclusion failed. -/
theorem collision (f : L → K) {x y : L} (hne : x ≠ y) (h : f x = f y) :
    let D : L → Set (Pomset.{u} L) := fun a => {Pomset.single a}
    Sentence.Holds (observe (relabel f D)) (.eq x y) ∧
      ¬ Sentence.Holds (observe D) (.le x y) :=
  Proofs.Logic.WhileInstitution.Pomsets.collision f hne h

end Silmaril.Logic.WhileInstitution.Pomsets
