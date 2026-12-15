module

public import Silmaril.Prelude.OffsetSet.Operations.Named.Defs

/-! Translation and padding preserve ownership of full labelled rows. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet.Operations

open Silmaril.OffsetSet Silmaril.OffsetSet.Operations

variable {L : Type*}

theorem owns_shift (d : Nat) (x : Named.Disjoint L) :
    Named.Owns (shiftRow d '' x.val.members) := by
  rintro _ _ i ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ a b
  simp only [shiftRow, bytes_shiftSpan] at a b
  obtain ⟨j, hj, rfl⟩ := a
  obtain ⟨k, hk, eq⟩ := b
  exact congrArg _ (x.owns hp hq hj (Nat.add_left_cancel eq ▸ hk))

theorem owns_padding (x : Named.Disjoint L) (g : SortedDisjoint)
    (h : Disjoint (covered x) (covered g)) :
    Named.Owns (withPadding x.val g.layout.spans).members := by
  rw [members_withPadding]
  have apart {p : Named.Row (Option L)} {s : Span} {i : Nat}
      (hp : p ∈ Named.relabel some x.val.members) (hs : s ∈ offsets g)
      (a : i ∈ bytes p.2) (b : i ∈ bytes s) : False := by
    obtain ⟨r, hr, rfl⟩ := hp
    exact Set.disjoint_left.mp h ⟨r.2, (Named.mem_offsets x _).mpr ⟨r.1, hr⟩, a⟩ ⟨s, hs, b⟩
  rintro p q i (hp | ⟨s, hs, rfl⟩) (hq | ⟨t, ht, rfl⟩) a b
  · exact Named.Owns.relabel x.owns some hp hq a b
  · exact (apart hp ht a b).elim
  · exact (apart hq hs b a).elim
  · exact congrArg _ (g.disjoint.unique hs ht a b)

end Silmaril.Proofs.Prelude.OffsetSet.Operations
