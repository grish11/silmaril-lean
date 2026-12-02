module

public import Silmaril.Crypto.Blake3.Wide.Defs

/-! # `compress1024`: one full 1024-byte BLAKE3 chunk in the kernel

`compress1024 root chunk v` is the output of one **full** 1024-byte chunk held as a little-endian
`Nat` `v` (byte `i` is `v / 256 ^ i % 256`; bytes `1024 …` of `v` are ignored). This is the
`KBytes` leaf form used by #6961's `Swar.chunkOutputNat`.

* `root = false`: the chunk's **chaining value**, with chunk counter `chunk`, for use as a leaf of
  a larger tree.
* `root = true`: the **root output** of a one-chunk input. Blocks `0 … 14` use counter `chunk`,
  and the last block uses counter `0` and the ROOT flag, as in `Swar.chunkOutputNat true`. For a
  real one-chunk BLAKE3 input the counter is `0`; its first 32 bytes, little-endian, are the hash.
  A ROOT output cannot be made from a chaining value: the last block must be recompressed.

The result is the packed 256-bit output, word `i` at bits `[32 i, 32 i + 32)`.

**Evaluation.** The sixteen block compressions are inherently sequential. Each is the SWAR
compression of #6961 at width 1 (rows of four 64-bit lanes), written for the kernel:
* every lane operation of a round is inlined with literal masks, so a round is one definition
  with no helper unfolding (`round`);
* the message permutation is applied by passing the sixteen words in permuted order to each
  of the seven rounds (`rounds`), so there is no message structure;
* lane rotation multiplies by `2^32 + 1` or `2^256 + 1`;
* the chaining value stays in row form between blocks.

The theorems (`Silmaril.Crypto.Blake3.Chunk1024.Thms`) prove `compress1024 root chunk v =
Swar.chunkOutputNat root chunk 1024 v` for all inputs, and hence the specification
`chunkOutput compress32` on the bytes `unpack 1024 v` or on any 1024-byte list.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Chunk1024

open Swar (Rows)

/-- One round on rows `a b c d` (four 32-bit lanes in 64-bit slots), message words `w0 … w15`:
`G` on the columns, then on the diagonals. The literals are the lane mask
`0xffffffff00000000…` (low 32 bits of each 64-bit slot), `2^256 + 1` and `2^256 - 1` (lane rotation
of a row: multiply, shift by 64 bits per lane, mask). They are written out rather than `let`-bound:
a `let` costs the kernel one more substitution into the rest of the round. -/
def round (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Rows :=
  -- columns
  let a1 := Nat.land (Nat.add (Nat.add a b) (Nat.add w0 (Nat.shiftLeft (Nat.add w2 (Nat.shiftLeft (Nat.add w4 (Nat.shiftLeft w6 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d a1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c1 := Nat.land (Nat.add c d1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b c1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let a1' := Nat.land (Nat.add (Nat.add a1 b1) (Nat.add w1 (Nat.shiftLeft (Nat.add w3 (Nat.shiftLeft (Nat.add w5 (Nat.shiftLeft w7 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d1' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d1 a1') 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c1' := Nat.land (Nat.add c1 d1') 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b1' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b1 c1') 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  -- diagonals: rotate rows `b c d` by one, two, three lanes
  let b2 := (Nat.land (Nat.shiftRight (Nat.mul b1' 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let c2 := (Nat.land (Nat.shiftRight (Nat.mul c1' 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let d2 := (Nat.land (Nat.shiftRight (Nat.mul d1' 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let a3 := Nat.land (Nat.add (Nat.add a1' b2) (Nat.add w8 (Nat.shiftLeft (Nat.add w10 (Nat.shiftLeft (Nat.add w12 (Nat.shiftLeft w14 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d3 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d2 a3) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c3 := Nat.land (Nat.add c2 d3) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b3 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b2 c3) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let a3' := Nat.land (Nat.add (Nat.add a3 b3) (Nat.add w9 (Nat.shiftLeft (Nat.add w11 (Nat.shiftLeft (Nat.add w13 (Nat.shiftLeft w15 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d3' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d3 a3') 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c3' := Nat.land (Nat.add c3 d3') 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b3' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b3 c3') 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  ⟨a3', (Nat.land (Nat.shiftRight (Nat.mul b3' 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff), (Nat.land (Nat.shiftRight (Nat.mul c3' 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff), (Nat.land (Nat.shiftRight (Nat.mul d3' 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩

/-- The seven rounds; round `r` reads the words through the `r`-th power of the message
permutation. -/
def rounds (r : Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Rows :=
  let r := round r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := round r.a r.b r.c r.d w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8
  let r := round r.a r.b r.c r.d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := round r.a r.b r.c r.d w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6
  let r := round r.a r.b r.c r.d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  let r := round r.a r.b r.c r.d w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7
  round r.a r.b r.c r.d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13

/-- `iv[0..4]` as a row. -/
def ivA : Nat := 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667

/-- `iv[4..8]` as a row. -/
def ivB : Nat := 0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f

/-- One block compression: chaining-value rows `a b`, `d` row (counter, length, flags), block
words `0 … 16` of `blk`. Returns the output chaining value as rows `(a ^^^ c, b ^^^ d)`. -/
def step (a b d blk : Nat) : Rows :=
  let r := rounds ⟨a, b, ivA, d⟩ (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

/-- One full 1024-byte chunk: its chaining value (`root = false`, chunk counter `chunk`), or the
root output of a one-chunk input (`root = true`). `v` holds the bytes little-endian. -/
def compress1024 (root : Bool) (chunk v : Nat) : Nat :=
  let d := Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0
  -- block 0: CHUNK_START
  let r := step ivA ivB (Nat.add d (Nat.shiftLeft 1 192)) v
  -- blocks 1 … 14: no flags
  let r := Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (step r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  -- block 15: CHUNK_END, and ROOT with counter 0 for a root output
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d (Nat.shiftLeft 2 192)
  let r := step r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b

end Silmaril.Crypto.Blake3.Chunk1024
