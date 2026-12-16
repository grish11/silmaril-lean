module

public import Silmaril.SSA.NominalResumptions.Bound

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Early ResumptionModel
variable {A W X : Type} [DecidableEq A] [Infinite A] [Nominal A W] [Nominal A X]
  {S : ActSig.{0}}

theorem bounded_leafExits (t : Tree S.R X) (s : Set (List W × Res A (X × W)))
    (hs : s ⊆ leafExits t) : Bounded (Code A W S) s := by
  choose b x w p e hp using fun a : s => hs a.property
  apply (bounded_iff _).2
  refine ⟨⟨fun a => .inr (a.val.1, b a, w a, p a), ?_⟩⟩
  intro i j h
  obtain ⟨hf, h⟩ := Prod.mk.inj (Sum.inr.inj h)
  obtain ⟨hb, h⟩ := Prod.mk.inj h
  obtain ⟨hw, he⟩ := Prod.mk.inj h
  have hx : x i = x j := Sum.inl.inj (Part.mem_unique (he ▸ hp i) (hp j))
  exact Subtype.ext (Prod.ext hf (by rw [e i, e j, hb, hw, hx]))

end Proofs
end Silmaril.SSA.NominalResumptions
