module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Module

@[expose] public section

/-! # Wax full lowering, T7: a target module is a Core module with a layout

`toCoreModule_eq_ok` is the exact correspondence: on the Core subset, the target module
syntax is in bijection with pairs of a `Silmaril.Wasm.Module` and a `Layout`. Nothing a
target module records (import grouping, table initializer form, compilation priorities,
names, `target_features`) is lost by projecting it, and nothing is invented by embedding.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

theorem toCoreModule_eq_ok (t : Target.Module) (m : Wasm.Module) (l : Layout) :
    toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreModule_eq_ok t m l

/-- Projecting an embedded module gives back the module and its layout. -/
theorem toCoreModule_toTargetModule {m : Wasm.Module} {l : Layout} {t : Target.Module}
    (h : toTargetModule m l = .ok t) : toCoreModule t = .ok (m, l) :=
  (toCoreModule_eq_ok t m l).mpr h

/-- Embedding a projected module with its layout gives back the target module. -/
theorem toTargetModule_toCoreModule {t : Target.Module} {m : Wasm.Module} {l : Layout}
    (h : toCoreModule t = .ok (m, l)) : toTargetModule m l = .ok t :=
  (toCoreModule_eq_ok t m l).mp h

/-- The embedding is injective in the module and the layout together. -/
theorem toTargetModule_injective {m m' : Wasm.Module} {l l' : Layout} {t : Target.Module}
    (h : toTargetModule m l = .ok t) (h' : toTargetModule m' l' = .ok t) : m = m' ∧ l = l' :=
  Prod.mk.inj (Except.ok.inj ((toCoreModule_toTargetModule h).symm.trans
    (toCoreModule_toTargetModule h')))

/-- `toTarget` (the plain layout) is undone by the projection. -/
theorem toCoreModule_toTarget {m : Wasm.Module} {t : Target.Module} (h : toTarget m = .ok t) :
    toCoreModule t = .ok (m, Layout.plain m) :=
  toCoreModule_toTargetModule h

end Silmaril.Wasm.Wax.Full.Bridge
