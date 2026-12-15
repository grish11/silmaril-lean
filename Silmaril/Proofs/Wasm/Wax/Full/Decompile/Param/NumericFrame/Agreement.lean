module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallDefs
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

variable {F G : Frame} {fs : List Frame} {C : Context}

theorem lookup (h : CallAgreement F fs C) (k : Nat) (u : Wasm.NumType) :
    C.locals[k]? = some ⟨.set, Ty.num u⟩ ↔ ∃ t, F.slots[k]? = some t ∧ u = .int t := by
  rw [h.locals, List.getElem?_map]
  cases F.slots[k]? <;> simp [eq_comm]

theorem target (h : CallAgreement F fs C) {j : Nat} {d ps rs}
    (hf : C.funcs[j]? = some d) (hs : funcOfDef? d = some (ps, rs)) :
    ∃ G, fs[j]? = some G ∧ ps.toList = (G.params G.result).map (fun t => Ty.num (.int t)) ∧
      rs.toList = [Ty.num (.int G.result)] := by
  rw [h.funcs, List.getElem?_map] at hf
  cases e : fs[j]? <;> simp [e] at hf
  subst d
  rw [funcOfDef_sig] at hs
  cases hs
  exact ⟨_, rfl, by simp [toList_nums, Frame.sig, Function.comp_def], by simp [toList_nums, Frame.sig]⟩

theorem inputs (h : CallAgreement F fs C) : IntegerInputs C where
  localInt k u hk := let ⟨t, _, ht⟩ := (lookup h k u).mp hk; ⟨t, ht⟩
  paramInt _ _ _ _ hf hs _ hv := by
    obtain ⟨_, _, hp, _⟩ := target h hf hs
    rw [hp] at hv
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨t, rfl⟩

theorem call (ag : CallAgreement F fs C) {f : Wasm.FuncIdx} {args : List Operand}
    (hg : fs[f.toNat]? = some G) (hp : (G.params G.result).map Wasm.NumType.int = args.map Operand.type)
    (h : ∀ a ∈ args, Value C a) : Value C (.call f (.int G.result) args) := by
  refine .call _ _ _ (d := sigDef (G.sig G.result)) (by simp [ag.funcs, hg]) (funcOfDef_sig _) ?_ ?_ h
  · simp [toList_nums, Frame.sig, hp, Function.comp_def]
  · simp [toList_nums, Frame.sig]

theorem entryAt (F : Frame) (fs : List Frame) (C : Context)
    (hf : C.funcs = fs.map fun G => sigDef (G.sig G.result)) : CallAgreement F fs (F.entryAt C) :=
  ⟨by simp [Frame.entryAt, Frame.slots, Context.funcBody, Function.comp_def], hf⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement
