module

public import Silmaril.Prelude.ScalarABI.Defs
public import Silmaril.Prelude.ABI.Thms

/-! # ABI instances for scalar fields -/

@[expose] public section
namespace Silmaril.ScalarABI

inductive WitABI where
  | canonical

inductive WasmABI where
  | linearMemory

/-- Interpret a table without introducing a second size provider. -/
@[instance_reducible] def Storage.aligned {A τ : Type} (abi : A) (table : τ → Storage) :
    ABI.Aligned abi τ where
  size t := (table t).size
  alignment t := (table t).align
  positive t := (table t).positive

instance (t : Target) : ABI.Aligned t CScalar := Storage.aligned t t.c
instance : ABI.Aligned Target.x86_64SysV CInt128 := Storage.aligned _ fun _ => .sixteen
instance (t : Target) : ABI.Aligned t Scalar := Storage.aligned t t.numeric
instance (t : Target) : ABI.Aligned t RustScalar := Storage.aligned t t.rust
instance : ABI.Aligned WitABI.canonical WitScalar := Storage.aligned _ WitScalar.storage
instance : ABI.Aligned WasmABI.linearMemory WasmNumeric := Storage.aligned _ WasmNumeric.storage

/-- Of the C tags modeled here, precisely the two long tags distinguish LP64 from LLP64. -/
theorem c_layout64_iff (k : CScalar) :
    ABI.SameLayout Target.x86_64SysV k Target.win64 k ↔ k ≠ .long ∧ k ≠ .unsignedLong := by
  cases k <;> decide

/-- The 8-byte numeric fields are exactly the ones whose alignment differs on i386. -/
theorem numeric_layout_i386_iff (k : Scalar) :
    ABI.SameLayout Target.i386SysV k Target.x86_64SysV k ↔ ABI.size Target.i386SysV k ≠ 8 := by
  cases k <;> decide

instance : ABI.PreservesSize Target.i386SysV Target.x86_64SysV (id : Scalar → Scalar) where
  sameSize k := by cases k <;> rfl

/-- These 64-bit targets agree on every fixed-width numeric layout. -/
theorem numeric_layout64 (k : Scalar) : ABI.SameLayout Target.x86_64SysV k Target.win64 k := by
  cases k <;> rfl

instance : ABI.PreservesLayout Target.x86_64SysV Target.win64 (id : Scalar → Scalar) :=
  ABI.PreservesLayout.of_sameLayout numeric_layout64

theorem rust_number (t : Target) (k : Scalar) : ABI.SameLayout t (.number k : RustScalar) t k :=
  rfl

instance (t : Target) : ABI.PreservesLayout t t RustScalar.number :=
  ABI.PreservesLayout.of_sameLayout fun k => (rust_number t k).symm

theorem wasm_natural_alignment (k : WasmNumeric) :
    2 ^ k.alignLog2 = ABI.alignment WasmABI.linearMemory k := by cases k <;> rfl

end Silmaril.ScalarABI
