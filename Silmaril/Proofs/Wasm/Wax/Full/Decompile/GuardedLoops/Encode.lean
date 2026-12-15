module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Bytes
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire

section

open Binary Target
open GuardedLoops.Slots (pair)

theorem pairWrites (p : Nat × Nat) (a : p.1 < 2 ^ 32) (b : p.2 < 2 ^ 32) :
    Decode.Emits (instrs (pair (R := .binary) id p)) (bytesOfPair p) := by
  intro st
  simp at a b
  simp [pair, bytesOfPair, instrs, instr, u32, u32?, a, b, StateT.run, bind, StateT.bind, Except.bind,
    byte, Binary.bytes, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure,
    Array.append_assoc]

theorem endWrites (a d : Nat) (h : a < 2 ^ 32) (k : d < 2 ^ 32) :
    Decode.Emits (instrs (terminal a d)) (endBytes a d) := by
  intro st
  simp at h k
  simp [terminal, endBytes, instrs, instr, u32, u32?, h, k, StateT.run, bind, StateT.bind, Except.bind,
    byte, Binary.bytes, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure,
    Array.append_assoc]
  rw [show uleb 1 = [1] by cbv]
  rfl

theorem loopWrites (a : Nat) (h : a < 2 ^ 32) {ts bs} (ih : Decode.Emits (instrs ts) bs) :
    Decode.Emits (instrs [wrap a ts]) (loopBytes a bs) := by
  intro st
  unfold Decode.Emits StateT.run at ih
  simp at h
  simp [wrap, Binary.blockType, loopBytes, instrs, instr, u32, u32?, h, StateT.run, bind, StateT.bind, Except.bind,
    byte, Binary.bytes, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
    Except.pure, Array.append_assoc, ih]

private theorem app (us vs : List BInstr) :
    instrs (us ++ vs) = (instrs us >>= fun _ => instrs vs) := by
  induction us <;> simp_all [instrs, bind_assoc]

theorem concat {ts us bs cs} (h : Decode.Emits (instrs ts) bs) (g : Decode.Emits (instrs us) cs) :
    Decode.Emits (instrs (ts ++ us)) (bs ++ cs) := by
  rw [app]
  intro st
  rw [StateT.run_bind, h st]
  simp only [bind, Except.bind]
  rw [g]
  simp [Array.append_assoc]

end

open Target Binary Binary.CoreGrammar
open GuardedLoops.Slots (pair start)

theorem armWrites {r c d} (p : Plan) (h : Within r c p) (hf : 2 + r ≤ 2 ^ 32)
    (hd : d + 2 * depth p < 2 ^ 32) : Decode.Emits (instrs (arm c d p)) (armBytes c d p) := by
  induction p generalizing c d with
  | exit => exact endWrites _ _ (Nat.lt_of_lt_of_le h.active hf) (by omega)
  | op a p ih =>
    exact concat (pairWrites _ (Nat.lt_of_lt_of_le h.pair.1 hf) (Nat.lt_of_lt_of_le h.pair.2 hf)) (ih h.op hd)
  | child q p iq ip =>
    simp only [depth] at hd
    exact concat (loopWrites _ (Nat.lt_of_lt_of_le h.active hf) (iq (d := d + 2) h.inner (by omega)))
      (ip (d := d) h.rest (by omega))

private theorem fragArm (p : Plan) (c : GuardedLoops.Slots.Cursor) (d : Nat) :
    Frag.list (arm c d p) = true := by
  induction p generalizing c d <;> simp_all [arm, terminal, pair, wrap, Frag.list, Frag.instr, Frag.blockType]

theorem frag (p : Plan) : Frag.list (GuardedLoops.code p) = true := by
  simp [GuardedLoops.code, wrap, Frag.list, Frag.instr, Frag.blockType, fragArm]

attribute [local cbv_opaque] arm coreArm armBytes
set_option maxRecDepth 8192

theorem projected (p : Plan) (hf : GuardedLoops.Fits p) :
    Bridge.toCoreInstrs (GuardedLoops.code p) = .ok ((moduleCore p).funcs.flatMap (·.body)) := by
  apply (Bridge.toCoreInstrs_eq_ok ..).mpr
  have h := embed p (whole p) hf.1 hf.2
  conv at h => lhs; cbv
  cbv
  erw [h]
  cbv

private theorem writes (p : Plan) (hf : GuardedLoops.Fits p) :
    Decode.Emits (expr (GuardedLoops.code p)) (expression p) := by
  have hw := armWrites p (whole p) hf.1 hf.2
  unfold Decode.Emits StateT.run at hw
  intro st
  simp [expr, GuardedLoops.code, wrap, expression, loopBytes, instrs, instr, Binary.blockType, u32, u32?,
    StateT.run, bind, StateT.bind, Except.bind, byte, Binary.bytes, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, hw,
    show uleb 0 = [0] by cbv, show uleb 1 = [1] by cbv]

theorem expressionLaw (p : Plan) (hf : GuardedLoops.Fits p) :
    Decode.Emits (expr (GuardedLoops.code p)) (expression p) ∧
      ∀ is, Bridge.toCoreInstrs (GuardedLoops.code p) = .ok is →
        Silmaril.Wasm.Binary.Core.Expr .all (expression p) is := by
  have hw := writes p hf
  refine ⟨hw, fun is proj => ?_⟩
  obtain ⟨bb, he, hg⟩ := expr_core (F := .all) (frag p) proj
  have eq := (he {}).symm.trans (hw {})
  have same : bb = expression p := by simpa [Except.toOption] using congrArg (fun r => r.toOption.map (·.2.bytes.toList)) eq
  exact same ▸ hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
