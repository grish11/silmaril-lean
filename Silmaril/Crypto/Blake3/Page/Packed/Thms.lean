module

public import Silmaril.Crypto.Blake3.Page.Packed.Defs
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Packed

/-! # One number per chunk: theorems

* `blake3HashPacked_eq`: the direct hash (no lists; `compress1024` per full chunk) is the existing
  paged hash `blake3HashSwar` of the same `PagedBytes Packed8192`, for every input: partial last
  chunk, empty string, single chunk (ROOT output) and any number of chunks (left-balanced tree).
* `blake3HashPacked_eq_hashFold`, `blake3HashPacked_ofBytes`, `hash?_blake3HashPacked`: so it is the
  BLAKE3 digest of the message.
* `blake3HashPacked_toPackedChunks`: a two-sector-per-chunk paged string
  (`PagedBytes Blake3Page`) and its one-number-per-chunk form (`toPackedChunks`, same size and
  bytes) hash the same.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.PagedBytes

open Crypto.Blake3

/-- **The direct hash is the existing paged hash.** -/
theorem blake3HashPacked_eq (x : PagedBytes Packed8192) : x.blake3HashPacked = x.blake3HashSwar :=
  Proofs.Crypto.Blake3.Page.Packed.blake3HashPacked_eq x

/-- **The digest respects the logical length.** -/
theorem blake3HashPacked_eq_hashFold (x : PagedBytes Packed8192) :
    x.blake3HashPacked = hashFold compress32 x.toBytes := by
  rw [blake3HashPacked_eq, blake3HashSwar_eq]

/-- **Every byte list.** -/
theorem blake3HashPacked_ofBytes (bs : List UInt8) :
    (ofBytes bs : PagedBytes Packed8192).blake3HashPacked = hashFold compress32 bs := by
  rw [blake3HashPacked_eq, blake3HashSwar_ofBytes]

/-- The relational specification. -/
theorem hash?_blake3HashPacked (x : PagedBytes Packed8192) (small : validSize x.size) :
    hash? (some ∘ compress32) x.toBytes = some x.blake3HashPacked := by
  rw [blake3HashPacked_eq]; exact hash?_blake3HashSwar x small

/-- The empty string (no pages) is the BLAKE3 digest of the empty input. -/
theorem blake3HashPacked_empty : (empty : PagedBytes Packed8192).blake3HashPacked = hashFold compress32 [] := by
  rw [blake3HashPacked_eq, blake3HashSwar_empty]

/-- Converting two sectors per chunk to one number per chunk keeps the message. -/
theorem toBytes_toPackedChunks (x : PagedBytes Blake3Page) : x.toPackedChunks.toBytes = x.toBytes := by
  simp only [toBytes, padded, pageList, toPackedChunks]
  rw [PageTree.toList_map', List.flatMap_map]
  congr 2; funext p
  show (Blake3Page.toPacked p).toListLE = p.toListLE
  rw [Blake3Page.toListLE_eq_unpack,
    show PackedNat.toListLE p.toPacked = KBytes.unpack (8192 / 8) p.toPacked.val from rfl,
    Blake3Page.val_toPacked]

/-- **Relation to the two-sector-per-chunk path.** -/
theorem blake3HashPacked_toPackedChunks (x : PagedBytes Blake3Page) :
    x.toPackedChunks.blake3HashPacked = x.blake3HashSwar := by
  rw [blake3HashPacked_eq_hashFold, toBytes_toPackedChunks, blake3HashSwar_eq]

end Silmaril.PagedBytes
