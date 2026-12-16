module

public import Silmaril.Prelude.CEnum.Reflection.Shape
public import Silmaril.Prelude.PointerMeta.Full

/-! # Only stored code metadata contributes to a discriminant -/

@[expose] public section
namespace Silmaril.CEnum

universe u

open ScalarABI PointerMeta

variable (T : Type) [CEnum T] [Ordinal T]
  [CLayout.HasType T] [CLayout.HasType (Code T)] [Stored T] [c : PointerMeta.Child (Code T)]

instance (priority := low) storedChildren : PointerMeta.Children T where
  child _ i := Fin.elim0 i
  policy := .tagOnly c.evidence.info

/-- A discriminant has no stored payload paths, even if its code metadata is unknown. -/
theorem stored_paths (p : Info → Bool) : paths T p = [] := rfl

theorem stored_pointerInfo : pointerInfo T = c.evidence.info := rfl

/-- The declared policy uses the same code metadata as the children.
There are no independent arm providers or fields to check. -/
theorem stored_fullIn_iff {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    FullIn abi T CScalar ↔ c.evidence.info = ofTree scalar (treeIn abi (Code T)) :=
  ⟨fun h => Policy.tagOnly.inj (Check.proof h).1,
    fun h => FullIn.ofAgrees abi T CScalar ⟨congrArg Policy.tagOnly h, rfl,
      h.trans (congrArg (ofTree scalar) (stored_treeIn T abi).symm),
      rfl, fun _ => ⟨.inl rfl, fun i => Fin.elim0 i⟩⟩⟩

theorem stored_full_iff : Full T CScalar ↔ c.evidence.info = ofTree scalar (treeOf (Code T)) :=
  stored_fullIn_iff T Target.x86_64SysV

/-- Open integers and flag combinations have word storage but no closed shape. -/
instance {S : Type u} [CEnum S] [c : PointerMeta.Child (Code S)] : HasPointerInfo (Open S) :=
  ⟨c.evidence.info⟩

instance {S : Type u} [CEnum S] [CFlags S] [c : PointerMeta.Child (Code S)] :
    HasPointerInfo (CFlags.Set S) := ⟨c.evidence.info⟩

end Silmaril.CEnum
