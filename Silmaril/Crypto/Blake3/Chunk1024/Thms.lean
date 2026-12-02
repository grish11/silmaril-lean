module

public import Silmaril.Crypto.Blake3.Chunk1024.Defs
public import Silmaril.Crypto.Blake3.Swar.Thms
import Silmaril.Proofs.Crypto.Blake3.Chunk1024.Compress

/-! # `compress1024` is BLAKE3 on one full chunk, for every input

Proofs are in `Silmaril.Proofs.Crypto.Blake3.Chunk1024.Compress`. The inlined round is
definitionally the proved wide round at width 1 (`Silmaril.Crypto.Blake3.Wide.stepW_eq`); the
sixteen blocks follow the specification chain and meet #6961's `Swar.chunkOutputNat`.

* `compress1024_eq`: `compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v`.
* `compress1024_unpack` (bytes of a packed `Nat`) and `compress1024_leVal` (any 1024-byte list):
  the specification `chunkOutput compress32` on those bytes, with chunk counter `chunk`; the
  chaining value for `root = false`, the root output for `root = true`.
* `hashSwar_eq_compress1024`, `hash_compress1024`: for a 1024-byte input, the BLAKE3 hash is the
  digest of `compress1024 true 0`.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Chunk1024

open Silmaril.KBytes

/-- The fast path is #6961's numeric chunk function, for every root flag, counter and value. -/
theorem compress1024_eq (root : Bool) (chunk v : Nat) :
    compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v :=
  Proofs.Crypto.Blake3.Chunk1024.compress1024_eq root chunk v

/-- **Packed `Nat` input.** `v` stands for its low 1024 little-endian bytes `unpack 1024 v`
(byte `i` is `v / 256 ^ i % 256`). -/
theorem compress1024_unpack (root : Bool) (chunk v : Nat) :
    compress1024 root chunk v =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, unpack 1024 v⟩)).toNat := by
  rw [compress1024_eq, Swar.chunkOutputNat_unpack]

/-- **Byte input.** Any 1024-byte list, packed little-endian by `leVal`. -/
theorem compress1024_leVal (root : Bool) (chunk : Nat) (bytes : Bytes) (h : bytes.length = 1024) :
    compress1024 root chunk (leVal bytes) =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, bytes⟩)).toNat := by
  rw [compress1024_eq, ← h, Swar.chunkOutputNat_leVal]

/-- A 1024-byte input is one chunk: its hash is the digest of the root output with counter `0`. -/
theorem hashSwar_eq_compress1024 (bytes : Bytes) (h : bytes.length = 1024) :
    Swar.hashSwar bytes = digestBytes (O256.toCV (BitVec.ofNat 256 (compress1024 true 0 (leVal bytes)))) :=
  Proofs.Crypto.Blake3.Chunk1024.hashSwar_eq bytes h

/-- End to end against the relational specification `hash?`. -/
theorem hash_compress1024 (bytes : Bytes) (h : bytes.length = 1024) :
    hash? (some ∘ compress32) bytes =
      some (digestBytes (O256.toCV (BitVec.ofNat 256 (compress1024 true 0 (leVal bytes))))) := by
  rw [← hashSwar_eq_compress1024 bytes h]
  exact Swar.hash_hashSwar bytes (by rw [h]; decide)

end Silmaril.Crypto.Blake3.Chunk1024
