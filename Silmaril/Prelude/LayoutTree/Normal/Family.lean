module

public import Silmaril.Prelude.LayoutTree.Normal.Thms
public import Silmaril.Prelude.TypeFamily.Union.Defs

/-! A DNF selection keeps the original root layout, even for a short arm. -/

@[expose] public section
namespace Silmaril.LayoutTree

instance {ι : Type} : UnionLike (TopUnion ι) (FlatStruct ι) where
  Index u := u.alternatives.Index
  packed _ := false
  arm := TopUnion.select
  bound _ _ := ⟨le_rfl, Nat.dvd_refl _⟩

end Silmaril.LayoutTree
