module

public import Silmaril.Prelude.ABI.Named.Defs

public section

namespace Silmaril.Proofs.Prelude.ABI.Named

open Silmaril.ABI Silmaril.OffsetSet

variable {α δ : Type*} (p : Plan α) (tailPad : Bool) (pad : Span → δ)

theorem owns_fields : Named.Owns (Named.listRows p.fieldRows) := by
  apply Named.owns_of_separate
  rw [p.fieldRows_spans, Plan.spans, Placement.spans, List.pairwise_map]
  exact (Placement.place_ordered p.fields).imp (fun h => .inr (.inr (.inl h)))

theorem owns_filled : Named.Owns (Named.listRows (p.filledRows tailPad pad)) := by
  apply Named.owns_of_separate
  rw [p.filledRows_spans, Plan.filled, Placement.filled, List.pairwise_map]
  exact (Placement.pieces_ordered p.fields tailPad).imp (fun h => .inr (.inr (.inl h)))

theorem owns_padding : Named.Owns (Named.listRows (p.paddingRows tailPad pad)) := by
  intro x y i hx hy hi hj
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  have e : s = t := (Placement.padding_disjoint p.fields tailPad).unique hs ht hi hj
  rw [e]

end Silmaril.Proofs.Prelude.ABI.Named
