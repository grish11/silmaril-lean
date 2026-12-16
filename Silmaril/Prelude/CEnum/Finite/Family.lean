module

public import Silmaril.Prelude.CEnum.Finite.Thms
public import Silmaril.Prelude.ValueFamily.Thms
public import Silmaril.Prelude.ValueFamily.Metadata

/-! # A finite value is a coproduct of nullary alternatives -/

@[expose] public section
namespace Silmaril.CEnum

variable (T : Type) [CEnum T] [o : Ordinal T] [IntegerCode (Code T)]

/-- Erased payload sources do not acquire a unit-valued variant family. -/
instance [Finite T] : ValueFamily.FamilyClass (ValueFamily.Descriptor T "enum") :=
  .const _ (Tag T) (fun _ => Unit)

variable [Finite T]

instance : ValueFamily.LabelsFamilyClass (ValueFamily.Descriptor T "enum") where
  labels _ := ⟨fun t => some (o.name t)⟩

instance : ValueFamily.OrderedFamilyClass (ValueFamily.Descriptor T "enum") where
  ordered _ := ⟨o.count, o.index, o.tagAt, o.tagAt_index, o.index_tagAt⟩

variable (F : ValueFamily.Descriptor T "enum")

instance : ValueFamily.Union T F := ⟨fun t _ => Finite.restore t⟩
instance : ValueFamily.GetTag T F := ⟨project⟩
instance : ValueFamily.Variant T F := ⟨fun _ => ()⟩

instance : ValueFamily.Coproduct T F where
  unpack_inject t _ := congrArg (fun s : Tag T => (⟨s, ()⟩ : ValueFamily.Payload F))
    (Finite.project_restore t)
  inject_unpack := Finite.restore_project

instance (priority := low) : DecidableEq (ValueFamily.Tag F) := fun a b =>
  decidable_of_iff (o.index a = o.index b)
    ⟨ValueFamily.Ordered.toFin_injective F, congrArg o.index⟩

theorem variants_named : ValueFamily.Named (Variants T) := fun _ => rfl

theorem variant_toFin (x : T) :
    ValueFamily.toFin (Variants T) (ValueFamily.getTag (Variants T) x) = variant x := rfl

end Silmaril.CEnum
