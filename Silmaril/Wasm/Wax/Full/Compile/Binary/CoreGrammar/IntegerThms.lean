module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Integer

public section

namespace Silmaril.Wasm.Wax.Full.Binary.CoreGrammar

open Decode Wasm.Binaryen.Exe

/-- The signed writer encodes the two's-complement interpretation of the bits. -/
theorem signed_bytes {n} (h : 0 < n) (b : BitVec n) (w : String) :
    Emits (sN n (signedOf n b.toNat) w) (encS b.toInt) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.signed_bytes h b w

theorem const32 (b : BitVec 32) :
    Emits (instr (.const (.i32 b.toNat.toUInt32))) (0x41 :: encS b.toInt) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.const32 b

theorem const64 (b : BitVec 64) :
    Emits (instr (.const (.i64 b.toNat.toUInt64))) (0x42 :: encS b.toInt) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.const64 b

theorem indexed (op k : Nat) (w) (h : k < 2 ^ 32) :
    Emits (do byte op; u32 k w) (op.toUInt8 :: encU k) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.indexed op k w h

theorem call_bytes (k : Nat) (h : k < 2 ^ 32) :
    Emits (instr (.call k)) (0x10 :: encU k) := by
  rw [Binary.instr]; exact indexed _ _ _ h

end Silmaril.Wasm.Wax.Full.Binary.CoreGrammar
