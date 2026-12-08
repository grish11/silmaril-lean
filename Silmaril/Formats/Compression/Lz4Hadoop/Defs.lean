module

public import Silmaril.Formats.Compression.Lz4Raw.Defs

/-! # Legacy Parquet LZ4 (codec 5): Hadoop-framed raw LZ4 blocks

parquet-format `Compression.md` (`04d56f291ff963e98bc37ab8100e2fc133ff583c`)
describes codec 5 only as "loosely based on the LZ4 compression algorithm,
but with an additional undocumented framing scheme" from the Hadoop
compression library. This module fixes one precise profile, taken from the
pinned reference implementations:

- Hadoop `BlockDecompressorStream` (release 3.3.6, SHA-256 `706b229e…70c1`):
  a block is a big-endian 32-bit original size, then one or more chunks, each
  a big-endian 32-bit compressed length followed by that many bytes, read
  until the block's output reaches the original size. An original size of
  zero means end of stream.
- Arrow C++ `Lz4HadoopCodec::TryDecompressHadoop` (`apache-arrow-26.0.1`,
  `cpp/src/arrow/util/compression_lz4.cc`, SHA-256 `29b57497…ae54`), used for
  footer codec 5. It reads a sequence of frames, each a big-endian 32-bit
  decompressed size, a big-endian 32-bit compressed size, and one raw LZ4 block
  decoded on its own to exactly that size. It requires exact consumption of
  the page slice. When that fails it falls back to decoding the whole slice as
  one raw LZ4 block.

**Profile** (`Frames`): zero or more frames, each one single-chunk Hadoop block.
Each frame has a big-endian 4-byte decompressed size `u` with `0 < u`, a
big-endian 4-byte compressed size `c`, and exactly `c` bytes forming one raw
LZ4 block. That block satisfies the existing spec-backed `Lz4Raw.Wire` grammar
and denotes, from empty history (`Lz4Raw.Denotes none []`), exactly `u` bytes.
The output is the concatenation in order, and the frames consume the stored
slice exactly. Both reference readers accept these streams.

Not admitted:
- frames with `u = 0`, which Hadoop treats as end of stream;
- Hadoop blocks with several chunks, which Arrow's reader misparses;
- Arrow's raw-block fallback for older parquet-cpp files;
- the LZ4 frame format.

Codec 5 is not codec 7: LZ4_RAW is a single raw block with no framing. No
resource limit appears here; the reader's output budget is separate. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Hadoop

/-- An unsigned number stored most significant byte first. -/
def beValue (bytes : List UInt8) : Nat := bytes.foldl (fun acc byte => 256 * acc + byte.toNat) 0

/-- The profile: single-chunk Hadoop blocks of raw LZ4, consuming the input exactly. -/
inductive Frames : List UInt8 → List UInt8 → Prop where
  | nil : Frames [] []
  | cons {size length body rest out more : List UInt8} {block : Lz4Raw.Block}
      (sizeField : size.length = 4) (lengthField : length.length = 4)
      (positive : 0 < beValue size) (bodyLength : body.length = beValue length)
      (wire : Lz4Raw.Wire body block) (denotes : Lz4Raw.Denotes none [] block out)
      (outLength : out.length = beValue size) :
      Frames rest more → Frames (size ++ length ++ body ++ rest) (out ++ more)

inductive Error where
  | truncatedPrefix
  | emptyBlock
  | outputLimit (remaining declared : Nat)
  | truncatedBlock (declared available : Nat)
  | block (reason : Lz4Raw.Error)
  | fuel
  deriving DecidableEq, Repr

/-- Decode frames under an output budget. Fuel bounds the number of frames. -/
def decodeFrames : Nat → Nat → List UInt8 → Except Error (List UInt8)
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error .fuel
  | fuel + 1, budget, input@(_ :: _) =>
    if input.length < 8 then .error .truncatedPrefix
    else
      let size := beValue (input.take 4)
      let length := beValue ((input.drop 4).take 4)
      let rest := input.drop 8
      if size = 0 then .error .emptyBlock
      else if budget < size then .error (.outputLimit budget size)
      else if rest.length < length then .error (.truncatedBlock length rest.length)
      else
        match Lz4Raw.decode ⟨length, length, size, size⟩ (rest.take length) with
        | .error reason => .error (.block reason)
        | .ok out =>
          match decodeFrames fuel (budget - size) (rest.drop length) with
          | .error reason => .error reason
          | .ok more => .ok (out ++ more)

/-- Decode a whole codec-5 page payload under an output budget. -/
def decode (budget : Nat) (input : List UInt8) : Except Error (List UInt8) :=
  decodeFrames input.length budget input

end Silmaril.Formats.Compression.Lz4Hadoop
