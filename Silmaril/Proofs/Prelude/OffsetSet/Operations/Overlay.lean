module

public import Silmaril.Prelude.OffsetSet.Operations.Overlay.Defs

/-! Byte ownership across structural and geometric operations. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet.Operations

open Silmaril.OffsetSet Silmaril.OffsetSet.Operations

variable {α β : Type*} [HasOffsets α] [HasOffsets β] (x : α) (y : β)

theorem disjoint_union_iff : PairwiseDisjoint (union x y) ↔
    PairwiseDisjoint x ∧ PairwiseDisjoint y ∧ Compatible x y := by
  constructor
  · intro h
    exact ⟨⟨fun a b => h.unique (Or.inl a) (Or.inl b)⟩,
      ⟨fun a b => h.unique (Or.inr a) (Or.inr b)⟩, fun _ a _ b ne =>
        Set.disjoint_left.mpr (fun _ i j => ne (h.unique (Or.inl a) (Or.inr b) i j))⟩
  · rintro ⟨a, b, c⟩
    refine ⟨?_⟩
    rintro s t i (hs | hs) (ht | ht) his hit
    · exact a.unique hs ht his hit
    · exact by_contra fun n => Set.disjoint_left.mp (c _ hs _ ht n) his hit
    · exact by_contra fun n => Set.disjoint_left.mp (c _ ht _ hs (Ne.symm n)) hit his
    · exact b.unique hs ht his hit

theorem inter_covers_shared (h : Compatible x y) :
    covered x ∩ covered y ⊆ covered (inter x y) := by
  rintro i ⟨⟨s, hs, a⟩, ⟨t, ht, b⟩⟩
  have eq : s = t := by_contra fun ne => Set.disjoint_left.mp (h s hs t ht ne) a b
  subst t
  exact ⟨s, ⟨hs, ht⟩, a⟩

theorem covered_geometricInter : covered (geometricInter x y) = covered x ∩ covered y := by
  ext i
  constructor
  · rintro ⟨_, ⟨_, s, hs, t, ht, rfl⟩, h⟩
    rw [bytes_clip] at h
    exact ⟨⟨s, hs, h.1⟩, ⟨t, ht, h.2⟩⟩
  · rintro ⟨⟨s, hs, his⟩, ⟨t, ht, hit⟩⟩
    have h : i ∈ bytes (clip s t) := (bytes_clip s t).symm ▸ ⟨his, hit⟩
    have pos : 0 < (clip s t).length := by
      simp only [bytes, Set.mem_Ico, Span.stop] at h
      omega
    exact ⟨_, ⟨pos, s, hs, t, ht, rfl⟩, h⟩

theorem disjoint_geometricInter (a : PairwiseDisjoint x) (b : PairwiseDisjoint y) :
    PairwiseDisjoint (geometricInter x y) := by
  refine ⟨?_⟩
  rintro _ _ i ⟨_, s, hs, t, ht, rfl⟩ ⟨_, u, hu, v, hv, rfl⟩ h k
  rw [bytes_clip] at h k
  rw [a.unique hs hu h.1 k.1, b.unique ht hv h.2 k.2]

end Silmaril.Proofs.Prelude.OffsetSet.Operations
