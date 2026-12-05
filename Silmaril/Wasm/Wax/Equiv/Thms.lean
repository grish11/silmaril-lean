module

public import Silmaril.Wasm.Wax.Equiv.Defs
public import Silmaril.Wasm.Wax.Elab.Defs
import Silmaril.Proofs.Wasm.Wax.Equiv

/-! # The lowering respects sugar equivalence

* Each sugar rule is identified by the normalizer `desugar`, and `desugar` is a congruence:
  sugar-equivalent programs have the same normal form (`desugar_of_sugarEq`).
* Hence sugar-equivalent modules lower to the same Core module (`lower_of_moduleSugarEq`),
  and so, by `toWasm_eq_iff`, to the same binary.

The converse fails: the lowering is **not** injective up to sugar equivalence. It also
identifies programs that differ by names of locals and labels, by the spelling of literals
(`16`, `0x10`, `1_6`), and by type annotations that inference recovers; see
`Silmaril.Wasm.Wax.Tests` for checked examples. Distinct normal forms are never
sugar-equivalent (`not_sugarEq_of_desugar_ne`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax

theorem desugar_lowerWhile (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
    desugar (lowerWhile l c s b) = lowerWhile l (desugar c) (desugarOpt s) (desugarList b) :=
  Proofs.desugar_lowerWhile l c s b

theorem desugar_of_step {a b : Instr} (h : Step a b) : desugar a = desugar b :=
  Proofs.step_desugar a b h

theorem desugar_of_sugarEq {a b : Instr} (h : SugarEq a b) : desugar a = desugar b :=
  Proofs.sugarEq_desugar h

theorem not_sugarEq_of_desugar_ne {a b : Instr} (h : desugar a ≠ desugar b) : ¬ SugarEq a b :=
  fun e => h (desugar_of_sugarEq e)

theorem desugarModule_of_moduleSugarEq {m m' : Module} (h : ModuleSugarEq m m') :
    desugarModule m = desugarModule m' :=
  Proofs.moduleSugarEq_desugar h

/-- Sugar-equivalent modules lower to the same Core module. -/
theorem lower_of_moduleSugarEq {m m' : Module} (h : ModuleSugarEq m m') : lower m = lower m' :=
  Proofs.lower_of_moduleSugarEq h

end Silmaril.Wasm.Wax
