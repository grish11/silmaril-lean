module

public import Silmaril.SSA.AssertionSigma.Stages.Defs

/-! # Partial representation over a general presheaf dominance -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B : PSh C}

theorem coherent_stageMay (p : D.Map A B) : D.Coherent (stageMay p) := by
  constructor
  · intro i
    exact (unions_iff_covers (fun _ _ => Set.mem_univ _)).mpr
      (covers_iff_represents.mpr ⟨_, fun _ _ => rfl⟩)
  · intro i U _ W _
    ext x
    exact ⟨fun ⟨y, h, a, b⟩ => ⟨⟨y, h, a⟩, y, h, b⟩,
      fun ⟨⟨y, h, a⟩, _, g, b⟩ => ⟨y, h, a, p.single g h ▸ b⟩⟩
  · rintro i j f Q x ⟨y, h, q⟩
    exact ⟨_, p.restrict f h, y, q, rfl⟩
  · intro i x
    refine ⟨_, p.domain_open x, fun j f => ?_⟩
    rw [stageMay, may_top]
    rfl

theorem stageMay_injective : Function.Injective (stageMay (D := D) (A := A) (B := B)) := by
  intro p q h
  ext i x y
  have e := Set.ext_iff.mp (congrFun (congrFun h i) {y}) x
  simpa [stageMay, may, Set.Nonempty] using e

/-- The four local tests characterize Kleisli arrows for any dominance.
The stage transformers uniquely determine the arrow. -/
theorem stage_representation (F : Stages A B) :
    D.Coherent F ↔ ∃! p : D.Map A B, stageMay p = F := by
  constructor
  · intro h
    have e (i : C) := powerset_partial_representation.mp ⟨h.unions i, h.meets i⟩
    choose v hv using fun i => (e i).exists
    have law (i : C) (Q : Set (B.obj (op i))) : F i Q = may (graph (v i)) Q := hv i Q trivial
    let g : PartialGraph A B :=
      { val := fun i => graph (v i)
        single := fun a b => Option.some.inj (a.symm.trans b)
        restrict := by
          intro i j f x y a
          have t : x ∈ F i {y} := by rw [law]; exact ⟨y, a, rfl⟩
          have k := h.restrict f {y} x t
          rw [law, Set.image_singleton] at k
          obtain ⟨_, b, rfl⟩ := k
          exact b }
    have opn {i : C} (x : A.obj (op i)) : D.Open (g.domain x) := by
      obtain ⟨s, o, e⟩ := h.domain x
      have same : s = g.domain x := by
        ext j f
        rw [e, law, may_top]
        rfl
      exact same ▸ o
    let p : D.Map A B := ⟨g, opn⟩
    have eq : stageMay p = F := funext fun i => funext fun Q => (law i Q).symm
    exact ⟨p, eq, fun _ a => stageMay_injective (a.trans eq.symm)⟩
  · rintro ⟨p, rfl, _⟩
    exact coherent_stageMay p

private theorem stage_slice (p : D.Map A B) (Q : Set (Points B)) (i : C) :
    stageMay p i (slice Q i) = slice (may (outcomes p) Q) i := by
  ext x
  exact ⟨fun ⟨y, a, b⟩ => ⟨_, ⟨y, a, rfl⟩, b⟩, fun ⟨_, ⟨y, a, rfl⟩, b⟩ => ⟨y, a, b⟩⟩

/-- Exact extension criterion for global Σ-observations. Distinct coherent
extensions can agree on the open tests. -/
theorem kleisli_iff_extension (t : Answer (D.tests B) → Answer (D.tests A)) :
    (∃ g : A ⟶ D.liftObj B, ∀ q, (t q).val = may (outcomes (D.decode g)) q.val) ↔
      ∃ F : Stages A B, D.Coherent F ∧ Extends F t := by
  constructor
  · rintro ⟨g, e⟩
    exact ⟨_, coherent_stageMay (D.decode g), fun q i => by rw [stage_slice, e]⟩
  · rintro ⟨F, h, e⟩
    obtain ⟨p, rfl, _⟩ := (stage_representation F).mp h
    refine ⟨D.classify p, fun q => ?_⟩
    rw [decode_classify]
    ext ⟨i, x⟩
    exact Set.ext_iff.mp ((e q i).symm.trans (stage_slice p q.val i)) x

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
