module

public import Silmaril.Prelude.ValueFamily.FieldLayouts
public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.CReflect.Typed

/-! # Typed providers and declaration order for C aggregates -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {A ι : Type} (abi : A) (F : Type) [Family.{0,0,0} F] [Ordered F] [Labels F]

/-- The slot index is the original tag. Missing labels display as ordinal numbers prefixed by #. -/
abbrev orderedSlots : CReflect.Slots where
  count := Ordered.count F
  Index := Tag F
  toFin := toFin F
  fromFin := fromFin F
  from_to := Ordered.from_to
  to_from := Ordered.to_from
  name t := (label? F t).getD ("#" ++ toString (toFin F t).val)
  type := El F

instance : SlotMap F (orderedSlots F) where
  count_eq := rfl
  type_eq t := by simp [orderedSlots, fromFin, toFin, Ordered.from_to]
  label_eq t n h := by simp [orderedSlots, fromFin, toFin, Ordered.from_to, h]

variable [l : FieldLayouts abi F] [r : FieldTrees abi F ι]

def fieldProvider (t : Tag F) : CReflect.Provider (El F t) ι (.explicit abi) :=
  @CReflect.Provider.explicit _ _ _ abi (l.atTag t) (r.atTag t)

end Silmaril.ValueFamily
