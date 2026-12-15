module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Target Binary Binary.CoreGrammar
open GuardedLoops.Slots (pair start Cursor)

private theorem enclosure (a : Nat) (h : a < 2 ^ 32) {ts bs} (ih : Decode.Emits (instrs ts) bs) :
    Decode.Emits (instrs [enclose a ts]) (blockBytes a bs) := by
  have hl := Wire.loopWrites a h ih
  unfold Decode.Emits StateT.run at hl
  simp only [instrs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hl
  intro st
  simp [enclose, blockBytes, instrs, instr, Binary.blockType, StateT.run, bind, StateT.bind, Except.bind,
    byte, Binary.bytes, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure,
    hl]

private theorem updateWrites (a : Nat) (h : a < 2 ^ 32) :
    Decode.Emits (instrs (updateOnly a)) (updateBytes a) := by
  intro st
  simp at h
  simp [updateOnly, updateBytes, instrs, instr, u32, u32?, h, StateT.run, bind, StateT.bind, Except.bind,
    byte, Binary.bytes, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure,
    Array.append_assoc]
  rw [show uleb 1 = [1] by cbv]
  rfl

private theorem branchWrites (d : Nat) (h : d < 2 ^ 32) :
    Decode.Emits (instrs [.localGet 1, .brIf d]) ([0x20, 1, 0x0d] ++ uleb d) := by
  intro st
  simp at h
  simp [instrs, instr, u32, u32?, h, StateT.run, bind, StateT.bind, Except.bind, byte, Binary.bytes,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, Array.append_assoc]
  rw [show uleb 1 = [1] by cbv]
  rfl

private theorem emitBody {r c t} (p : Tree) (h : Within r c p.layout) (hf : 2 + r ≤ 2 ^ 32)
    (hd : largestAt t p < 2 ^ 32) : Decode.Emits (instrs (numericAt t c p)) (bodyBytesAt t c p) := by
  induction p generalizing t c with
  | step => exact updateWrites _ (Nat.lt_of_lt_of_le h.active hf)
  | exit => exact Wire.endWrites _ _ (Nat.lt_of_lt_of_le h.active hf) hd
  | before i p ih =>
    simp only [largestAt, max_lt_iff] at hd
    exact Wire.concat (branchWrites _ hd.1) (ih h hd.2)
  | op a p ih =>
    exact Wire.concat (Wire.pairWrites _ (Nat.lt_of_lt_of_le h.pair.1 hf) (Nat.lt_of_lt_of_le h.pair.2 hf)) (ih h.op hd)
  | nest q p iq ip =>
    simp only [largestAt, max_lt_iff] at hd
    exact Wire.concat (enclosure _ (Nat.lt_of_lt_of_le h.active hf) (iq h.inner hd.1)) (ip h.rest hd.2)
  | bare q p iq ip =>
    simp only [largestAt, max_lt_iff] at hd
    exact Wire.concat (Wire.loopWrites _ (Nat.lt_of_lt_of_le h.active hf) (iq h.inner hd.1)) (ip h.rest hd.2)

private theorem fragment (t : Trail) (p : Tree) (c : Cursor) : Frag.list (numericAt t c p) = true := by
  induction p generalizing t c <;> simp_all [numericAt, updateOnly, terminal, pair, enclose, wrap, Frag.list, Frag.instr, Frag.blockType]

theorem inFrag (w : Root) (p : Tree) : Frag.list (codeOf p w) = true := by
  cases w <;> simp [codeOf, numeric, enclose, wrap, Frag.list, Frag.instr, Frag.blockType, fragment]

attribute [local cbv_opaque] numericAt instructionsAt bodyBytesAt
set_option maxRecDepth 8192

theorem bodyProjects (w : Root) (p : Tree) (hf : Limits p) :
    Bridge.toCoreInstrs (codeOf p w) = .ok ((core p w).funcs.flatMap (·.body)) := by
  apply (Bridge.toCoreInstrs_eq_ok ..).mpr
  have h := embedding p (whole p.layout) hf.1 hf.2
  conv at h => lhs; cbv
  cases w <;> cbv <;> erw [h] <;> cbv

private theorem writesExpr (w : Root) (p : Tree) (hf : Limits p) :
    Decode.Emits (expr (codeOf p w)) (exprBytes p w) := by
  have he := emitBody p (whole p.layout) hf.1 hf.2
  have hb : Decode.Emits (instrs [match w with
      | .wrapped => enclose 0 (numeric start p)
      | .bare => wrap 0 (numeric start p)]) (rootBytes w (bodyBytes start p)) := by
    cases w
    · exact enclosure 0 (by decide) he
    · exact Wire.loopWrites 0 (by decide) he
  have hw := Wire.concat hb (Wire.pairWrites (0, 1) (by decide) (by decide))
  change Decode.Emits (instrs (codeOf p w)) _ at hw
  unfold Decode.Emits StateT.run at hw
  intro st
  simp [expr, exprBytes, GuardedLoops.Wire.bytesOfPair, StateT.run, bind, StateT.bind, Except.bind, byte, Binary.bytes,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hw,
    show uleb 0 = [0] by cbv, show uleb 1 = [1] by cbv]
  rfl

theorem expressionLaw (w : Root) (p : Tree) (hf : Limits p) :
    Decode.Emits (expr (codeOf p w)) (exprBytes p w) ∧
      ∀ is, Bridge.toCoreInstrs (codeOf p w) = .ok is →
        Silmaril.Wasm.Binary.Core.Expr .all (exprBytes p w) is := by
  have hw := writesExpr w p hf
  refine ⟨hw, fun is proj => ?_⟩
  obtain ⟨bb, he, hg⟩ := expr_core (F := .all) (inFrag w p) proj
  have eq := (he {}).symm.trans (hw {})
  have same : bb = exprBytes p w := by simpa [Except.toOption] using congrArg (fun r => r.toOption.map (·.2.bytes.toList)) eq
  exact same ▸ hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
