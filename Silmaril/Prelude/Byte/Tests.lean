module

import Silmaril.Prelude.Byte.Defs

/-! # Concrete byte literals and lossless changes of representation -/

open Silmaril.Prelude (Byte)

example : Byte = UInt8 := rfl
example : (0xff : Byte).toBitVec = 0xff#8 := rfl
example : (256 : Byte) = 0 := rfl
example (n : Nat) : (UInt8.ofNat n : Byte).toNat = n % 256 := rfl

example (b : Byte) : UInt8.ofBitVec b.toBitVec = b := rfl
example (v : BitVec 8) : (UInt8.ofBitVec v : Byte).toBitVec = v := rfl
example (b : Byte) : b.toBitVec.toNat = b.toNat := rfl

example (b : Byte) : UInt8.ofFin b.toFin = b := rfl
example (i : Fin 256) : (UInt8.ofFin i : Byte).toFin = i := rfl
example (b : Byte) : b.toFin.val = b.toNat := rfl
