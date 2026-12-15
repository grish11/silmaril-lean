module

public import Silmaril.Prelude.Image.Defs

/-! # Singletons, equivalence of images and its partial equivalence on a domain -/

public section

namespace Silmaril

universe u v w x
variable {V : Type v} {S : Type u} {T : Type w} {U : Type x}
variable [Image V S] [Image V T] [Image V U] {a : S} {b : T} {c : U} {v : V}

theorem IsAtom.canonImage (h : IsAtom V a) (hv : IsImage a v) : CanonImage a v :=
  ⟨hv, fun hw => h.unique hw hv⟩

theorem isCanon_iff : IsCanon V a ↔ ∃ v : V, CanonImage a v :=
  ⟨fun h => h.exists_image.imp fun _ hv => h.toIsAtom.canonImage hv,
   fun ⟨_, h⟩ => h.isCanon⟩

/-- Even two explicitly supplied evaluators for the same relation agree. -/
theorem Canon.value_unique (f g : Canon V S) (s : S) : f.value s = g.value s :=
  (g.spec s _).1 ((f.spec s _).2 rfl)

theorem ImageEq.refl (s : S) : ImageEq V s s := fun _ => Iff.rfl

theorem ImageEq.symm (h : ImageEq V a b) : ImageEq V b a := fun v => (h v).symm

theorem ImageEq.trans (h : ImageEq V a b) (k : ImageEq V b c) : ImageEq V a c :=
  fun v => (h v).trans (k v)

theorem ImageEq.hasImage (h : ImageEq V a b) (ha : HasImage V a) : HasImage V b :=
  ⟨ha.exists_image.imp fun v hv => (h v).1 hv⟩

theorem ImageEq.canonImage (h : ImageEq V a b) (ha : CanonImage a v) : CanonImage b v :=
  ⟨(h v).1 ha.mem, fun hw => ha.only ((h _).2 hw)⟩

theorem CanonImage.valEq (ha : CanonImage a v) (hb : CanonImage b v) : ValEq V a b :=
  ⟨ha.isCanon, hb.isCanon, fun w => (ha.iff_eq w).trans (hb.iff_eq w).symm⟩

theorem valEq_iff : ValEq V a b ↔ ∃ v : V, CanonImage a v ∧ CanonImage b v :=
  ⟨fun h => (isCanon_iff.1 h.1).imp fun _ ha => ⟨ha, h.2.2.canonImage ha⟩,
   fun ⟨_, ha, hb⟩ => ha.valEq hb⟩

theorem valEq_iff_imageEq [IsCanon V a] [IsCanon V b] : ValEq V a b ↔ ImageEq V a b :=
  ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

theorem valEq_iff_canon_eq [Canon V S] [Canon V T] :
    ValEq V a b ↔ canon V a = canon V b :=
  ⟨fun h => (Canon.image b).only ((h.2.2 _).1 (Canon.image a).mem),
   fun e => (Canon.image a).valEq (e.symm ▸ Canon.image b)⟩

theorem ValEq.symm (h : ValEq V a b) : ValEq V b a := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem ValEq.trans (h : ValEq V a b) (k : ValEq V b c) : ValEq V a c :=
  ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩

/-- An explicit setoid, so it does not compete with the carrier's own setoid. -/
@[expose, instance_reducible] def Image.setoid (V : Type v) (S : Type u) [Image V S] : Setoid S :=
  ⟨ImageEq V, ImageEq.refl, ImageEq.symm, ImageEq.trans⟩

variable {D : S → Prop} {s t r : S}

theorem ImageEqOn.symm (h : ImageEqOn V D s t) : ImageEqOn V D t s :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem ImageEqOn.trans (h : ImageEqOn V D s t) (k : ImageEqOn V D t r) : ImageEqOn V D s r :=
  ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩

@[simp] theorem imageEqOn_self_iff : ImageEqOn V D s s ↔ D s :=
  ⟨And.left, fun h => ⟨h, h, ImageEq.refl s⟩⟩

@[simp] theorem valEq_self_iff : ValEq V s s ↔ IsCanon V s :=
  imageEqOn_self_iff (D := IsCanon V)

theorem Image.agrees_iff [Setoid S] [Image.Agrees V S D] (hs : D s) (ht : D t) :
    s ≈ t ↔ ImageEq V s t :=
  ⟨Respects.respects hs ht, Reflects.reflects hs ht⟩

theorem Image.agrees [Setoid S] [Image.Agrees V S] : s ≈ t ↔ ImageEq V s t :=
  agrees_iff (D := fun _ => True) trivial trivial

end Silmaril
