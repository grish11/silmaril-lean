module

public import Silmaril.Prelude.ScalarABI.Defs
public import Silmaril.Prelude.ABI.Defs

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
instance (t : Target) : ABI.Aligned t Scalar := Storage.aligned t t.numeric
instance (t : Target) : ABI.Aligned t RustScalar := Storage.aligned t t.rust
instance : ABI.Aligned WitABI.canonical WitScalar := Storage.aligned _ WitScalar.storage
instance : ABI.Aligned WasmABI.linearMemory WasmNumeric := Storage.aligned _ WasmNumeric.storage

/-- These 64-bit targets agree on every fixed-width numeric layout. -/
theorem numeric_layout64 (k : Scalar) : ABI.SameLayout Target.x86_64SysV k Target.win64 k := by
  cases k <;> rfl

theorem rust_number (t : Target) (k : Scalar) : ABI.SameLayout t (.number k : RustScalar) t k :=
  rfl

theorem wasm_natural_alignment (k : WasmNumeric) :
    2 ^ k.alignLog2 = ABI.alignment WasmABI.linearMemory k := by cases k <;> rfl

end Silmaril.ScalarABI
