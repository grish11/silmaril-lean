module

public import Silmaril.Prelude.ABI.Placement.Defs
public import Silmaril.Prelude.ABI.Thms
public import Batteries.Data.List.Basic

/-! # Pointwise agreement determines geometry, independently of labels -/

@[expose] public section

namespace Silmaril.ABI

open OffsetSet

universe u v w z
variable {A : Type u} {B : Type w} {τ : Type v} {σ : Type z}
variable {a : A} {b : B} {xs : List τ} {ys : List σ}

theorem field_eq_iff [Aligned a τ] [Aligned b σ] (x : τ) (y : σ) :
    field a x = field b y ↔ SameLayout a x b y := by
  simp [field, sameLayout_iff, SameSize, SameAlignment]

namespace Plan

@[simp] theorem tags_ofFn (f : τ → Placement.Field) (xs : List τ) : (ofFn f xs).tags = xs := by
  simp [tags, ofFn, Function.comp_def]

@[simp] theorem fields_ofFn (f : τ → Placement.Field) (xs : List τ) :
    (ofFn f xs).fields = xs.map f := by simp [fields, ofFn, Function.comp_def]

/-- Ordered sizes and alignments agree. This remembers even zero-width fields. -/
abbrev SameGeometry (p : Plan τ) (q : Plan σ) : Prop := p.fields = q.fields

variable {p : Plan τ} {q : Plan σ}

theorem SameGeometry.spans (h : p.SameGeometry q) : p.spans = q.spans := congrArg Placement.spans h
theorem SameGeometry.extent (h : p.SameGeometry q) : p.extent = q.extent := congrArg Placement.extent h
theorem SameGeometry.alignment (h : p.SameGeometry q) : p.alignment = q.alignment :=
  congrArg Placement.alignment h

theorem SameGeometry.endOffset (h : p.SameGeometry q) (tailPad : Bool) :
    p.endOffset tailPad = q.endOffset tailPad := congrArg (Placement.endOffset · tailPad) h
theorem SameGeometry.padding (h : p.SameGeometry q) (tailPad : Bool) :
    p.padding tailPad = q.padding tailPad := congrArg (Placement.padding · tailPad) h
theorem SameGeometry.filled (h : p.SameGeometry q) (tailPad : Bool) :
    p.filled tailPad = q.filled tailPad := congrArg (Placement.filled · tailPad) h

theorem sameGeometry_ofFn {f : τ → Placement.Field} {g : σ → Placement.Field} {R : τ → σ → Prop}
    (he : ∀ x y, R x y → f x = g y) (h : List.Forall₂ R xs ys) :
    (ofFn f xs).SameGeometry (ofFn g ys) := by
  simp only [SameGeometry, fields_ofFn]
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, he _ _ h, ih]

end Plan

theorem dense_agree [HasSize a τ] [HasSize b σ]
    (h : List.Forall₂ (fun x y => SameSize a x b y) xs ys) :
    (dense a xs).SameGeometry (dense b ys) :=
  Plan.sameGeometry_ofFn (fun _ _ e => congrArg Placement.Field.packed e) h

theorem natural_agree [Aligned a τ] [Aligned b σ]
    (h : List.Forall₂ (fun x y => SameLayout a x b y) xs ys) :
    (natural a xs).SameGeometry (natural b ys) :=
  Plan.sameGeometry_ofFn (fun x y e => (field_eq_iff x y).2 e) h

theorem denseNamed_erase [HasSize a τ] {ι : Type _} (xs : List (ι × τ)) :
    (denseNamed a xs).SameGeometry (dense a (xs.map Prod.snd)) := by
  simp [Plan.SameGeometry, denseNamed, dense]

theorem naturalNamed_erase [Aligned a τ] {ι : Type _} (xs : List (ι × τ)) :
    (naturalNamed a xs).SameGeometry (natural a (xs.map Prod.snd)) := by
  simp [Plan.SameGeometry, naturalNamed, natural]

theorem dense_map [HasSize a τ] [HasSize b σ] (f : τ → σ) [PreservesSize a b f] (xs : List τ) :
    (dense a xs).SameGeometry (dense b (xs.map f)) := by
  apply dense_agree
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (PreservesSize.sameSize x) ih

theorem natural_map [Aligned a τ] [Aligned b σ] (f : τ → σ) [PreservesLayout a b f] (xs : List τ) :
    (natural a xs).SameGeometry (natural b (xs.map f)) := by
  apply natural_agree
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (PreservesLayout.sameLayout f x) ih

end Silmaril.ABI
