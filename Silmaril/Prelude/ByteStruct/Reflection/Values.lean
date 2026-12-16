module

public import Silmaril.Prelude.ByteStruct.Reflection.Defs
public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.ValueFamily.Metadata
public import Silmaril.Prelude.ValueFamily.Thms

/-! # Value families for reflected records

A nominal enumeration indexes the same table of typed projections as the C
record. None of the value dictionaries needs a layout, ABI or byte image. -/

@[expose] public section
namespace Silmaril.ByteStruct.ReflectedField
open ValueFamily

variable {T τ : Type} {n : Nat}

/-- Check the inverse on finite positions with a single list equation. -/
theorem index_get (tags : List τ) (index : τ → Fin tags.length)
    (h : tags.map (fun t => (index t).val) = List.range tags.length)
    (i : Fin tags.length) : index (tags.get i) = i := by
  apply Fin.ext
  simpa using congrArg (fun xs : List Nat => xs[i.val]?) h

variable (F : Type) (ms : Fin n → ReflectedField T) (index : τ → Fin n)

abbrev family : Family F := ⟨τ, fun t => (ms (index t)).type⟩
abbrev labels : @Labels F (family F ms index) :=
  @Labels.mk _ (family F ms index) (fun t => some (ms (index t)).name)
abbrev intersection : @Intersection T F (family F ms index) :=
  @Intersection.mk _ _ (family F ms index) (fun t => (ms (index t)).get)

variable (atIndex : Fin n → τ)
  (left : ∀ t, atIndex (index t) = t) (right : ∀ i, index (atIndex i) = i)

abbrev order : @Ordered F (family F ms index) :=
  @Ordered.mk _ (family F ms index) n index atIndex left right
theorem slotMap :
    @SlotMap F (family F ms index) (labels F ms index) (order F ms index atIndex left right)
      (structLike ms).fields :=
  @SlotMap.mk F (family F ms index) (labels F ms index) (order F ms index atIndex left right)
    _ rfl (fun _ => rfl) (fun _ _ h => (Option.some.inj h).symm)

end Silmaril.ByteStruct.ReflectedField
