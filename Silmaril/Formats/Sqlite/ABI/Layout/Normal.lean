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

-- The private catalogue mixes products and unions. Register only checked declarations.
public instance : HasConjLayoutTreeIn abi (Object InternalStruct.context) Atom := ⟨rfl⟩
public instance : HasConjLayoutTreeIn abi (Object InternalStruct.str) Atom := ⟨rfl⟩
public instance : HasConjLayoutTreeIn abi (Object InternalStruct.backup) Atom := ⟨rfl⟩
public instance : HasConjLayoutTreeIn abi (Object InternalStruct.walIndexHdr) Atom := ⟨rfl⟩
public instance : HasConjLayoutTreeIn abi (Object InternalStruct.cellInfo) Atom := ⟨rfl⟩
public instance : HasConjLayoutTreeIn abi (Object InternalStruct.hiddenIndexInfo) Atom := ⟨rfl⟩
public instance : HasConjLayoutTreeIn abi V35300.Backup Atom := ⟨rfl⟩

example : HasConjLayoutTree V35004.Backup Atom := inferInstance
example : HasConjLayoutTreeIn abi V35103.Backup Atom := inferInstance
example : HasConjLayoutTree V35304.Backup Atom := inferInstance
example : HasConjLayoutTreeIn abi V35401.Backup Atom := inferInstance
#check_failure conjOf V35103.VdbeOp
#check_failure conjIn abi V35300.P4
#check_failure conjIn abi V35401.VdbeOp
example (s : PublicStruct) : HasConjLayoutTree (Stable.Struct s) Atom := inferInstance
example : (dnfIn abi V35401.VdbeOp).layout = layoutIn abi V35401.VdbeOp := dnfIn_layout _ _
example (u : InternalUnion) : ¬ HasConjLayoutTreeIn abi (Object u) Atom :=
  fun h => Bool.false_ne_true h.structOnly
example : ¬ HasConjLayoutTree V35401.VdbeOp Atom :=
  fun h => (by decide +kernel : (treeOf V35401.VdbeOp).ty.structOnly ≠ true) h.structOnly
#check_failure dnfOf (Stable.Opaque .backup)

end Silmaril.SqliteABI
