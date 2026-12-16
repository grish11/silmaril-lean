module

public import Silmaril.SSA.NominalResumptions.Early

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Early
open ResumptionModel
variable {A W X : Type} [DecidableEq A] [Infinite A] [Nominal A W] [Nominal A X]
  {S : ActSig.{0}}

/-- A bound for all three sets at a given input part. There is no
factor for the result type or for an auxiliary environment state. -/
abbrev Code (A W : Type) (S : ActSig.{0}) :=
  (List W ⊕ (ℕ → W)) ⊕ (List W × Finset A × W × Path S.R)

/-- An envelope for projected exits, allowing every frame word and
every restricted final part paired with a tree leaf. -/
def leafExits (t : Tree S.R X) : Set (List W × Res A (X × W)) :=
  {z | ∃ (b : Finset A) (x : X) (w : W) (p : Path S.R),
    z.2 = Res.mk b (x, w) ∧ Sum.inl x ∈ t.val p}

omit [DecidableEq A] [Infinite A] [Nominal A W] in
theorem bounded_coverage (s : Set (List W ⊕ (ℕ → W))) : Bounded (Code A W S) s :=
  (bounded_iff s).2 ⟨⟨fun x => .inl x.val, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩⟩

omit [DecidableEq A] [Infinite A] [Nominal A W] in
theorem bounded_divergence (s : Set (List W)) : Bounded (Code A W S) s :=
  (bounded_iff s).2 ⟨⟨fun x => .inl (.inl x.val),
    fun _ _ h => Subtype.ext (Sum.inl.inj (Sum.inl.inj h))⟩⟩

end Early

end Silmaril.SSA.NominalResumptions
