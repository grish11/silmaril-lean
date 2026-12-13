module

public import Silmaril.Prelude.SQLite.Defs
public import Silmaril.Prelude.SQLite.Real.Thms
public import Silmaril.Prelude.Image.Thms

/-! # SQLite kind coherence and typed projections -/

@[expose] public section

namespace Silmaril.SQLite

namespace Real

export Relational.Real (ofBits_bits bits_injective)

@[simp] theorem ofBits_eq_none (bits : UInt64) :
    ofBits bits = none ↔ (Float.Model.ofBits bits).isNaN = true := by
  change ofBits bits = none ↔ IEEE754.Bits64.isNaN bits = true
  simp [ofBits]

end Real

universe u
variable {S : Type u} [SQLite.Image S] {s : S}

namespace NullableAgrees

variable [Image? S] [NullableAgrees S] [Canon? S]

theorem canon?_eq_some_iff (s : S) (v : Value) :
    canon Value? s = some v ↔ IsImage s v :=
  (eq_comm.trans (Silmaril.Canon.spec s (some v)).symm).trans (some_iff s v)

/-- A partial non-null interpretation may be empty precisely at SQL NULL. -/
theorem canon?_eq_none_iff (s : S) : canon Value? s = none ↔ ¬ HasImage Value s := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h ⟨v, hv⟩ => h v ((canon?_eq_some_iff s v).2 hv),
    fun h v e => h ⟨v, (canon?_eq_some_iff s v).1 e⟩⟩

/-- Simultaneous canonical interpretations agree on the tag and payload. -/
theorem canon?_eq_some [Canon S] (s : S) : canon Value? s = some (canon Value s) :=
  (canon?_eq_some_iff s _).2 (Silmaril.Canon.image s).mem

end NullableAgrees

theorem nullable_canonImage {v : Value} (h : CanonImage s v) :
    @CanonImage S Value? (nullableImage S) s (some v) :=
  letI := nullableImage S
  ⟨h.mem, fun {w} hw => by cases w with
    | none => exact hw.elim
    | some _ => exact congrArg some (h.only hw)⟩

namespace Kind

variable {k l : Kind} {x : k.Payload} {y : l.Payload}

@[simp] theorem kind_tag (k : Kind) (x : k.Payload) : (k.tag x).kind = k := by
  cases k <;> rfl

theorem tag_injective (k : Kind) : Function.Injective k.tag := by
  cases k <;> intro a b h <;> cases h <;> rfl

theorem tag_payload (v : Value) (h : v.kind = k) : k.tag (h ▸ v.payload) = v := by
  cases h
  cases v <;> rfl

/-- A canonical SQL image excludes even membership with any other tag. -/
theorem CanonImage.kind_eq (h : k.CanonImage s x) (g : l.IsImage s y) : k = l := by
  simpa using congrArg Value.kind (h.only g).symm

/-- Kind constraints can coincide on an empty relation. One witness suffices
to prove disjointness everywhere else. -/
theorem Image.unique [k.Image S] [l.Image S] (h : HasImage Value s) : k = l :=
  let ⟨_, hv⟩ := h.exists_image
  (Image.kind_eq (k := k) s hv).symm.trans (Image.kind_eq (k := l) s hv)

theorem CanonImage.project (h : k.CanonImage s x) :
    @Silmaril.CanonImage S k.Payload (k.projectImage S) s x :=
  letI := k.projectImage S
  ⟨h.mem, fun hw => k.tag_injective (h.only hw)⟩

/-- Only a fixed kind licenses the converse. A projection alone can hide
images of other kinds. -/
theorem canonImage_of_project [k.Image S]
    (h : @Silmaril.CanonImage S k.Payload (k.projectImage S) s x) : k.CanonImage s x :=
  ⟨h.mem, fun {v} hv =>
    let e := tag_payload v (Image.kind_eq (k := k) s hv)
    e.symm.trans (congrArg k.tag (h.only ((congrArg (Silmaril.IsImage s) e).mpr hv)))⟩

/-- A canonical typed projection on a fixed-kind carrier gives an evaluator
for the original SQL relation. This conversion is explicit in both directions. -/
@[instance_reducible] def canonOfProject (k : Kind) (S : Type u) [SQLite.Image S] [k.Image S]
    (f : @Silmaril.Canon k.Payload S (k.projectImage S)) : SQLite.Canon S :=
  letI := k.projectImage S
  letI := f
  ⟨fun s => k.tag (f.value s), fun s v =>
    (canonImage_of_project (k := k) (Silmaril.Canon.image s)).iff_eq v⟩

variable [SQLite.Canon S]

@[simp] theorem tag_value (k : Kind) [k.Canon S] (s : S) :
    k.tag (k.value s) = canon Value s :=
  tag_payload _ _

theorem canonImage_value (k : Kind) [k.Canon S] (s : S) : k.CanonImage s (k.value s) := by
  rw [Kind.CanonImage, tag_value]
  exact Silmaril.Canon.image s

/-- Opt in locally with `letI := k.projectImage S` and `letI := k.projectCanon S`.
There is no global instance for the payload type of an arbitrary SQL carrier. -/
@[instance_reducible] def projectCanon (k : Kind) (S : Type u)
    [SQLite.Image S] [SQLite.Canon S] [k.Canon S] :
    @Silmaril.Canon k.Payload S (k.projectImage S) :=
  letI := k.projectImage S
  ⟨k.value, fun s x => (k.canonImage_value s).project.iff_eq x⟩

end Kind
end Silmaril.SQLite
