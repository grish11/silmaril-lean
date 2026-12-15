module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.SourceThms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open NumericBody Frame.Wire Wasm.Binaryen.Exe

private def Good (i : Wasm.Instr) : Prop :=
  encInstr i = .ok (atom i) ∧ Wasm.Binary.Core.Instr.dataIdxs i = [] ∧ (atom i).length ≤ 11

private theorem get (k : Wasm.LocalIdx) : Good (.localGet k) := by
  have h := encIdx_length_le_five k
  simp [pure, Except.pure, Good, encInstr, atom, Wasm.Binary.Core.Instr.dataIdxs]; omega

private theorem put (k : Wasm.LocalIdx) : Good (.localSet k) := by
  have h := encIdx_length_le_five k
  simp [pure, Except.pure, Good, encInstr, atom, Wasm.Binary.Core.Instr.dataIdxs]; omega

private theorem call (k : Wasm.FuncIdx) : Good (.call k) := by
  have h := encIdx_length_le_five k
  simp [pure, Except.pure, Good, encInstr, atom, Wasm.Binary.Core.Instr.dataIdxs]; omega

private theorem lit (t : Wasm.IntType) (b : BitVec t.width) : Good (.intConst t b) := by
  have h := encS_toInt_length_le t b
  have : sConstBound t ≤ 11 := by cases t <;> decide
  simp [pure, Except.pure, Good, encInstr, atom, Wasm.Binary.Core.Instr.dataIdxs]; omega

private theorem bin (t : Wasm.IntType) (o : Wasm.IntBinOp) : Good (.intBinOp t o) := by
  simp [pure, Except.pure, Good, encInstr, atom, Wasm.Binary.Core.Instr.dataIdxs]

private def All (is : List Wasm.Instr) := ∀ i ∈ is, Good i

private theorem join {a b} (h : All a) (g : All b) : All (a ++ b) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (g i)

private theorem args (as : List Operand) (h : ∀ a ∈ as, All a.term.flatten) :
    All (Fold.flattenList (as.map Operand.term)) := by
  induction as with
  | nil => simp [All, Fold.flattenList]
  | cons a as ih => exact join (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem tree {C a} (inputs : IntegerInputs C) (h : Value C a) :
    ∀ t, a.type = .int t → All a.term.flatten := by
  induction h <;> intro t ht
  case float | fbin => cases ht
  case int u b => simpa [All, Operand.int, Fold.Term.flatten, Fold.flattenList, Fold.withBodies] using lit u b
  case get k u hk => simpa [All, Operand.get, Fold.Term.flatten, Fold.flattenList, Fold.withBodies] using get k
  case ibin u o a b _ _ hs ha hb =>
    have g : All [.intBinOp u o] := by simpa [All] using bin u o
    simpa [Operand.ibin, Fold.Term.flatten, Fold.flattenList, Fold.withBodies] using
      join (join (ha _ hs.1) (hb _ hs.2)) g
  case call f u as d ps rs hf hs hp hr _ ih =>
    have g : All [.call f] := by simpa [All] using call f
    apply join (args as ?_) g
    intro a ha
    obtain ⟨v, hv⟩ := inputs.paramInt _ _ _ _ hf hs (.num a.type) (hp.symm ▸ List.mem_map_of_mem ha)
    exact ih a ha v (by simpa using hv)

private theorem all {C t xs ws} (inputs : IntegerInputs C) (h : Body C (.int t) xs ws) :
    All (Fold.flattenList xs) := by
  induction h with
  | last hv eq => simpa [Fold.flattenList] using tree inputs hv t eq
  | put k hv hk _ ih =>
    obtain ⟨u, hu⟩ := inputs.localInt _ _ hk
    have g : All [.localSet k] := by simpa [All] using put k
    simpa [Fold.flattenList, Fold.Term.flatten, Fold.withBodies] using join (join (tree inputs hv u hu) g) ih

private theorem encode {is} (h : All is) :
    encInstrs is = .ok (is.flatMap atom) ∧ is.flatMap Wasm.Binary.Core.Instr.dataIdxs = [] ∧
      (is.flatMap atom).length ≤ 11 * is.length := by
  induction is with
  | nil => simp [pure, Except.pure, encInstrs]
  | cons i is ih =>
    obtain ⟨a, b, c⟩ := h i (by simp)
    obtain ⟨x, y, z⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp [-List.length_flatMap, pure, Except.pure, encInstrs, a, x, b, y, bind, Except.bind]; omega

theorem expression {C t xs ws} (inputs : IntegerInputs C) (h : Body C (.int t) xs ws) :
    let code := Fold.flattenList xs
    encExpr code = .ok (expr code) ∧ Wasm.Binary.Core.Expr.dataIdxs code = [] ∧
      (expr code).length ≤ 11 * code.length + 1 := by
  obtain ⟨a, b, c⟩ := encode (all inputs h)
  simp [-List.length_flatMap, pure, Except.pure, encExpr, a, expr, Wasm.Binary.Core.Expr.dataIdxs, b, bind, Except.bind, c]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
