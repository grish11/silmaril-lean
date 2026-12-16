module

public import Silmaril.Prelude.CEnum.Finite.Thms
public import Silmaril.Prelude.ValueFamily.Thms
public import Silmaril.Prelude.ValueFamily.Metadata

/-! # A finite value is a coproduct of nullary alternatives -/

@[expose] public section
namespace Silmaril.CEnum

variable (T : Type) [CEnum T] [o : Ordinal T] [IntegerCode (Code T)]

/-- Erased payload sources do not acquire a unit-valued variant family. -/
instance [Finite T] : ValueFamily.Family (Variants T) := ⟨Tag T, fun _ => Unit⟩

variable [Finite T]

instance : ValueFamily.Labels (Variants T) := ⟨fun t => some (o.name t)⟩

instance : ValueFamily.Ordered (Variants T) :=
  ⟨o.count, o.index, o.tagAt, o.tagAt_index, o.index_tagAt⟩

instance : ValueFamily.Union T (Variants T) := ⟨fun t _ => Finite.restore t⟩
instance : ValueFamily.GetTag T (Variants T) := ⟨project⟩
instance : ValueFamily.Variant T (Variants T) := ⟨fun _ => ()⟩

instance : ValueFamily.Coproduct T (Variants T) where
  unpack_inject t _ := congrArg (fun s : Tag T => (⟨s, ()⟩ : ValueFamily.Payload (Variants T)))
    (Finite.project_restore t)
  inject_unpack := Finite.restore_project

/-- Decide equality of this family's indices without requiring a derived
equality on the user's type. -/
instance (priority := low) : DecidableEq (ValueFamily.Tag (Variants T)) := fun a b =>
  decidable_of_iff (o.index a = o.index b)
    ⟨ValueFamily.Ordered.toFin_injective (Variants T), congrArg o.index⟩

theorem variants_named : ValueFamily.Named (Variants T) := fun _ => rfl

theorem variant_toFin (x : T) :
    ValueFamily.toFin (Variants T) (ValueFamily.getTag (Variants T) x) = variant x := rfl

end Silmaril.CEnum
