module

public import Silmaril.SSA.NominalResumptions.Accessible

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel

variable {A : Type} [DecidableEq A] (Fml X : NomSet A)

/-- The pinned supported polynomial of returns and thread nodes. Fork
stores a continuation for each thread name and one for the child. -/
@[implicit_reducible] def heads : NomSet A ⥤ NomSet A where
  obj Y := nominalSet A (Head A Fml X Y)
  map f := asHom (Head.map (arrow f))
  map_id _ := Hom.ext Head.map_id
  map_comp f g := Hom.ext (Head.map_comp (arrow f) (arrow g))

@[implicit_reducible] def empty (A : Type) : NomSet A :=
  letI := Nominal.discrete A Empty
  nominalSet A Empty

/-- No return constructor is inhabited. -/
abbrev nodes := heads Fml (empty A)

/-- Total space of the heterogeneous family of response types. -/
abbrev Responses (A : Type) := Σ k : ThrKind, ThrKind.Ret A k

/-- Finite support reflects along an injective equivariant map. -/
theorem pull_support {G : Type} {S T : Type} [MulAction (FinPerm G) S] [MulAction (FinPerm G) T]
    {m : S → T} (inj : Function.Injective m) (eqv : ∀ (π : FinPerm G) x, m (π • x) = π • m x)
    {z : S} {s : Set G} (h : Supports s (m z)) : Supports s z :=
  fun π hπ => inj ((eqv π z).trans (h π hπ))

end Silmaril.SSA.NominalResumptions
