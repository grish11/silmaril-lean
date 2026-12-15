module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

variable {F G : Frame} {fs : List Frame} {C : Context}

theorem CallAgreement.lookup (h : CallAgreement F fs C) (k : Nat) (u : Wasm.NumType) :
    C.locals[k]? = some ⟨.set, Ty.num u⟩ ↔ ∃ t, F.slots[k]? = some t ∧ u = .int t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement.lookup h k u

theorem CallAgreement.target (h : CallAgreement F fs C) {j : Nat} {d ps rs}
    (hf : C.funcs[j]? = some d) (hs : funcOfDef? d = some (ps, rs)) :
    ∃ G, fs[j]? = some G ∧ ps.toList = (G.params G.result).map (fun t => Ty.num (.int t)) ∧
      rs.toList = [Ty.num (.int G.result)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement.target h hf hs

theorem CallAgreement.inputs (h : CallAgreement F fs C) : IntegerInputs C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement.inputs h

theorem CallAgreement.call (ag : CallAgreement F fs C) {f : Wasm.FuncIdx} {args : List Operand}
    (hg : fs[f.toNat]? = some G) (hp : (G.params G.result).map Wasm.NumType.int = args.map Operand.type)
    (h : ∀ a ∈ args, Value C a) : Value C (.call f (.int G.result) args) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement.call ag hg hp h

theorem CallAgreement.entryAt (F : Frame) (fs : List Frame) (C : Context)
    (hf : C.funcs = fs.map fun G => sigDef (G.sig G.result)) : CallAgreement F fs (F.entryAt C) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Agreement.entryAt F fs C hf

theorem Frame.Agrees.calls (h : F.Agrees C) : CallAgreement F [F] C :=
  ⟨h.locals, h.funcs⟩

theorem Pair.agrees (P : Pair) (t : Wasm.IntType) :
    CallAgreement (P.frame t) P.table (P.entry t) :=
  CallAgreement.entryAt _ _ _ rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
