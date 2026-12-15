module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Grammar
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Located
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Conditions.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Conditions Decompile.Param
open NumericBody (Frame)

private theorem operands {F table t i c} (h : Expr F table t i c) : occInstr i = [] := by
  refine Expr.rec (motive_1 := fun _ i _ _ => occInstr i = [])
    (motive_2 := fun _ is _ _ => occInstrs is = []) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; simp [occInstr, occDesc]
  · intro t b lo lop li lc
    cases t <;> simp only [kLitAt, litCoreAt] <;> split <;> simp [occInstr, occDesc]
  · intros; simp [occInstr, occDesc, *]
  · intros; simp [occInstr, occDesc, occInstrs, *]
  · intros; simp [occInstr, occDesc, *]
  · simp [occInstrs]
  · intros; simp [occInstrs, *]

private theorem statements {F table is c} (h : Stmts F table is c) : occInstrs is = [] := by
  induction h with
  | last hv => simp [occInstrs, operands hv]
  | put _ _ _ _ hv _ ih => simp [occInstrs, occInstr, occDesc, operands hv, ih]

private theorem declarations {k ts ds} (h : Decls k ts ds) (js) :
    occInstrs (ds ++ js) = occInstrs js := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    obtain ⟨_, _, _, rfl, _⟩ := hd
    simp [occInstrs, occInstr, occDesc, occOptInstr, ih]

theorem noConditions {F table ds js k ts c} (hd : Decls k ts ds) (hs : Stmts F table js c) :
    occInstrs (ds ++ js) = [] := by rw [declarations hd, statements hs]

theorem closed {F : Frame} (name A B L) {table ds js k ts c} (eq : L.body = ds ++ js)
    (hd : Decls k ts ds) (hs : Stmts F table js c) :
    Pipeline.openConds (moduleAt F name A B L) = [] := by
  simp [Pipeline.openConds, collect_eq_occModule, occModule, moduleAt, tyAt, fnAt, attr,
    occLocatedFields, occLocatedField, occField, occAttrs, occAttr, occOptInstr, occInstr,
    occDesc, eq, noConditions hd hs]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
