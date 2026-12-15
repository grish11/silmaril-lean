module

public import Silmaril.Prelude.LayoutTree.Defs

/-! Member labels for C type descriptions. Array elements share their labels. -/

@[expose] public section
namespace Silmaril.LayoutTree

/-- A table indexed by declaration order at each record. -/
inductive Names where
  | anonymous
  | fields (n : Nat) (label : Fin n → String) (children : Fin n → Names)

class HasNames (T : Type) where
  names : Names

instance (priority := low) (T : Type) : HasNames T := ⟨.anonymous⟩

variable {ι A : Type}

/-- A mismatched table cannot rename any member of that record. -/
def Tree.label : Tree ι → Names → Tree ι
  | t, .anonymous => t
  | .leaf id f, _ => .leaf id f
  | .named s t, names => .named s (t.label names)
  | .array t n, names => .array (t.label names) n
  | .record k p n ms, .fields m names children =>
    if h : n = m then
      .record k p n fun i => .named (names (i.cast h)) ((ms i).label (children (i.cast h)))
    else .record k p n ms

@[simp] theorem Tree.label_layout (t : Tree ι) (names : Names) :
    (t.label names).layout = t.layout := by
  induction t generalizing names <;> cases names <;> simp [label, layout, *]
  split <;> simp [layout, *]

variable (abi : A) [ABI.Aligned abi ScalarABI.CScalar] (T : Type) [CLayout.HasType T]

/-- Derivation helpers also usable for C unions with a scalar type description. -/
abbrev selectedLayout : HasLayout T := ⟨layoutIn abi T⟩

abbrev namedTreeIn [HasNames T] : HasLayoutTreeIn abi T ScalarABI.CScalar where
  tree := (resolve abi (CLayout.HasType.ty T)).label (HasNames.names T)
  layout_eq := (Tree.label_layout _ _).trans (resolve_layout abi _)

abbrev selectedTree [HasNames T] : @HasLayoutTree T ScalarABI.CScalar (selectedLayout abi T) :=
  @HasLayoutTree.mk T _ (selectedLayout abi T)
    ((resolve abi (CLayout.HasType.ty T)).label (HasNames.names T))
    ((Tree.label_layout _ _).trans (resolve_layout abi _))

end Silmaril.LayoutTree
