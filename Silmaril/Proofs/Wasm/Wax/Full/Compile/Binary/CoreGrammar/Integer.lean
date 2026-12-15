module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar

open Silmaril.Wasm.Wax.Full Binary.Decode Wasm.Binaryen.Exe

private theorem signed {n} (h : 0 < n) (b : BitVec n) :
    Binary.signedOf n b.toNat = b.toInt := by
  rw [BitVec.toInt_eq_toNat_cond, Binary.signedOf]
  have e : 2 ^ n = 2 * (2 ^ (n - 1) : Nat) := by
    rw [← Nat.pow_succ']; congr 1; omega
  simp only [e, Nat.mul_lt_mul_left (by decide : 0 < 2)]
  rw [← e]; push_cast; rfl

theorem signed_bytes {n} (h : 0 < n) (b : BitVec n) (w : String) :
    Emits (Binary.sN n (Binary.signedOf n b.toNat) w) (encS b.toInt) := by
  rw [← signed h b]
  exact (const_case h b.isLt).1

theorem indexed (op k : Nat) (w) (h : k < 2 ^ 32) :
    Emits (do Binary.byte op; Binary.u32 k w) (op.toUInt8 :: encU k) := by
  rw [← Bridge.uleb_eq_encU]
  exact emits_bind (emits_byte op) (emits_u32 w h)

theorem const32 (b : BitVec 32) :
    Emits (Binary.instr (.const (.i32 b.toNat.toUInt32))) (0x41 :: encS b.toInt) := by
  rw [Binary.instr, show b.toNat.toUInt32.toNat = b.toNat from Nat.mod_eq_of_lt b.isLt]
  exact emits_bind (emits_byte 0x41) (signed_bytes (by decide) b _)

theorem const64 (b : BitVec 64) :
    Emits (Binary.instr (.const (.i64 b.toNat.toUInt64))) (0x42 :: encS b.toInt) := by
  rw [Binary.instr, show b.toNat.toUInt64.toNat = b.toNat from Nat.mod_eq_of_lt b.isLt]
  exact emits_bind (emits_byte 0x42) (signed_bytes (by decide) b _)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar
