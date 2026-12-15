module

public import Silmaril.Formats.Sqlite.ABI.Layout.Defs
public import Silmaril.Prelude.LayoutTree.Normal.Thms

/-! Conjunction evidence for complete SQLite declaration families without embedded unions. -/

namespace Silmaril.SqliteABI

variable {A : Type} (abi : A) [ABI.Aligned abi Atom]

public instance (a : Atom) : HasConjLayoutTreeIn abi (Object a) Atom := ⟨rfl⟩
public instance (a : Alias) : HasConjLayoutTreeIn abi (Object a) Atom := ⟨rfl⟩
public instance (s : PublicStruct) : HasConjLayoutTreeIn abi (Object s) Atom :=
  ⟨by cases s <;> rfl⟩
public instance (t : MethodTable) : HasConjLayoutTreeIn abi (Object t) Atom :=
  ⟨by cases t <;> rfl⟩

example (s : PublicStruct) : HasConjLayoutTree (Stable.Struct s) Atom := inferInstance
example : (dnfIn abi V35401.VdbeOp).layout = layoutIn abi V35401.VdbeOp := dnfIn_layout _ _
example (u : InternalUnion) : ¬ HasConjLayoutTreeIn abi (Object u) Atom :=
  fun h => Bool.false_ne_true h.structOnly
example : ¬ HasConjLayoutTree V35401.VdbeOp Atom :=
  fun h => (by decide +kernel : (treeOf V35401.VdbeOp).ty.structOnly ≠ true) h.structOnly
#check_failure dnfOf (Stable.Opaque .backup)

end Silmaril.SqliteABI
