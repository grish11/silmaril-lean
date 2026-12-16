module

public import Silmaril.Prelude.PointerMeta.Full
public import Silmaril.Prelude.PointerMeta.ShapeThms

/-! # Freedom of stored tags and independently typed alternatives -/

public section
namespace Silmaril.PointerMeta

open CReflect LayoutTree

theorem Policy.free_tag {policy : Policy} {x : Info} (h : policy.summary x = .free) :
    policy.tagInfo = .free := by
  cases policy <;> first | rfl | exact h | exact ((Policy.tagged_free _ _).mp h).1

theorem Policy.free_payload {policy : Policy} {x : Info} (h : policy.summary x = .free)
    (stores : policy.storesPayload) : x = .free := by
  cases policy <;> first | exact h | exact ((Policy.tagged_free _ _).mp h).2 | cases stores

theorem Info.nested_free_iff (x : Info) : x.nested = .free ↔ x = .free := by
  cases x <;> decide

variable {ι : Type} {sh : Shape} {t : Tree ι} {p : Profile}

theorem policyOf_tag (b : Binding sh t) (r : b.Providers p) [e : TagInfo (tagType? b)]
    (present : (tagType? b).isSome) : (policyOf b r).tagInfo = e.child.info := by
  cases b <;> first | rfl | cases present

theorem policyOf_arm (b : Binding sh t) (r : b.Providers p) [TagInfo (tagType? b)]
    (v : sh.variants.Index) (present : (armProvider b r v).isSome) :
    (policyOf b r).storesPayload := by
  cases b <;> first | rfl | cases present

variable [Leaves ι] (T : Type) [HasShape T] [arms : ArmInfo T]
  [c : Children T] [Overrides T] [HasPointerInfo T]
  {b : Binding (shapeOf T) t} {r : b.Providers p} [e : TagInfo (tagType? b)]

theorem Agrees.arm (h : Agrees T b r) (v : (shapeOf T).variants.Index)
    {ref : Provider ((shapeOf T).variants.type v) ι p} (selected : armProvider b r v = some ref) :
    ofTree Leaves.info ref.tree = (arms.child v).info ∧
      (arms.child v).info.nested = (fields T v).summary := by
  have hv := (h.2.2.2.2 ((shapeOf T).variants.toFin v)).1
  rw [Slots.from_to, selected] at hv
  simpa using hv

variable [PointerFree T]

theorem Agrees.tag_free (h : Agrees T b r) (present : (tagType? b).isSome) :
    e.child.info = .free := by
  rw [← policyOf_tag b r present, ← h.2.2.2.1]
  exact Policy.free_tag (h.2.1.symm.trans (PointerFree.free T))

theorem Agrees.payload_free (h : Agrees T b r) (stores : (policyOf b r).storesPayload)
    (v : (shapeOf T).variants.Index) : (fields T v).summary = .free := by
  rw [← h.2.2.2.1] at stores
  have hv := Policy.free_payload (h.2.1.symm.trans (PointerFree.free T)) stores
  exact (fields_free_iff T v).mpr ((variants_free_iff T).mp hv v)

theorem Agrees.arm_free (h : Agrees T b r) (v : (shapeOf T).variants.Index)
    {ref : Provider ((shapeOf T).variants.type v) ι p} (selected : armProvider b r v = some ref) :
    (arms.child v).info = .free := by
  have stores := policyOf_arm b r v (by rw [selected]; rfl)
  exact (Info.nested_free_iff _).mp ((h.arm T v selected).2.trans (h.payload_free T stores v))

end Silmaril.PointerMeta
