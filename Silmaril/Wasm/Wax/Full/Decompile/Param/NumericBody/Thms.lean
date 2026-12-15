module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.Recognize
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.Production
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.Read

public section

/-! # Recovering single-result numeric bodies

`readFunc_of_valid` derives the context and operand boundaries from the
validated module. `read_iff` characterizes recognition by the independent
grammar and exact Core instruction list. `production` identifies the
validator's ordered writes, the folded forest and the ordinary statement AST
before declarations are prepended. These laws stop before module rendering,
parsing and compilation. They make no claim about execution.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

variable {C : Context} {t : Wasm.NumType} {xs : List Fold.Term} {ws : List (Instr Loc)}

/-- Trees accepted at operand positions have precisely the given syntax and type. -/
theorem infer_iff {x a} : infer C x = some a ↔ Value C a ∧ a.term = x :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.infer_iff

/-- Complete operands can be used with the call and statement combinators. -/
theorem reifies {a} (h : Value C a) : Reifies C a.term.flatten a.type a.term a.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.reifies h

theorem statements_iff : statements C t xs = some ws ↔ Body C t xs ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.statements_iff

/-- Validation preserves any older stack and records every original store.
The production fold and conversion recover the specified trees and statements. -/
theorem production (h : Body C t xs ws) :
    (∀ S g rest, checkSeq atomC tyOkC C S false g (Fold.flattenList xs ++ rest) =
      withWrites (writes xs) (checkSeq atomC tyOkC C (S ++ [Ty.num t]) false g rest)) ∧
    Fold.fold Stack.oracle ⟨C, [], false⟩ (Fold.flattenList xs) = xs ∧
    ∀ tys depth, Convert.forest tys depth xs = .ok (ws, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.production h

theorem read_iff {code} :
    read C t code = some (xs, ws) ↔ Body C t xs ws ∧ Fold.flattenList xs = code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.read_iff

/-- Equal instruction lists determine all operand boundaries and the ordinary AST. -/
theorem unique {ys vs} (h : Body C t xs ws) (k : Body C t ys vs)
    (eq : Fold.flattenList xs = Fold.flattenList ys) : xs = ys ∧ ws = vs :=
  Prod.mk.inj (Option.some.inj ((read_iff.mpr ⟨h, eq⟩).symm.trans (read_iff.mpr ⟨k, rfl⟩)))

/-- On valid Core the contexts and forest always exist. The only remaining
conditions are the result shape and membership in the grammar at this index. -/
theorem readFunc_of_valid {m n f} (valid : ModuleValid m) (atIndex : m.funcs[n]? = some f) :
    ∃ M C forests, Stack.moduleContext? m = some M ∧
      Stack.funcState? M f = some ⟨C, [], false⟩ ∧
      Stack.foldModule? m = some forests ∧
      forests[n]? = some (Fold.fold Stack.oracle ⟨C, [], false⟩ f.body) ∧
      ∀ xs ws, readFunc m n = some (xs, ws) ↔
        ∃ t, C.return_ = some [Ty.num t] ∧ Body C t xs ws ∧ Fold.flattenList xs = f.body :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.readFunc_of_valid valid atIndex

/-- A recognized body occupies the same position in the production module
fold and converts to exactly the statements used by `Convert.funcField`. -/
theorem readFunc_sound {m n xs ws} (valid : ModuleValid m) (h : readFunc m n = some (xs, ws)) :
    ∃ f forests, m.funcs[n]? = some f ∧ Fold.flattenList xs = f.body ∧
      Stack.foldModule? m = some forests ∧ forests[n]? = some xs ∧
      Convert.forest m.typeDefinitions 1 xs = .ok (ws, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.readFunc_sound valid h

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
