module

public import Silmaril.Prelude.NBytes.Binary.Defs
import Silmaril.Prelude.NBytes.Thms
import Silmaril.Proofs.Prelude.NBytes.Binary

/-! # N-ary ↔ binary byte-sequence conversions: theorems

## `toKBytes` theorems (require `wf = true` only where noted)
* `toKBytes_wf` — the rope is always well-formed.
* `toKBytes_len_eq` — `(toKBytes t).len = t.toList.length` (always).
* `toKBytes_toList_eq` — `(toKBytes t).toList = t.toList.map UInt8.ofNat` (always).
* `toKBytes_byteLen_eq` — `(toKBytes t).len = t.byteLen` (requires `wf = true`).

## `ofKBytes` theorems (unconditional)
* `wf_ofKBytes` — always well-formed.
* `byteLen_ofKBytes` — `(ofKBytes kb).byteLen = kb.len`.

## `flatByteBranch` theorems (unconditional)
* `wf_flatByteBranch` — always well-formed.
* `toList_flatByteBranch` — `(flatByteBranch bs).toList = bs.map (· % 256)`.
* `byteLen_flatByteBranch` — `(flatByteBranch bs).byteLen = bs.length`.
* `singleByte_toList` — single-byte leaf: `NTree.leaf (1, b).toList = [b % 256]`
  (stated in `Defs`).

## No structural inverse
`ofKBytes (toKBytes t)` is a chain of single-byte leaves and need not equal `t`.
`toKBytes (ofKBytes kb)` is a chain of single-byte leaves, denotationally equivalent.
Only their `toList` denotations (up to `UInt8.ofNat`) agree.
-/

@[expose] public section
namespace Silmaril.NBytes

open Silmaril.Proofs.Prelude.NBytes.Binary

/-! ## `toKBytes` -/

/-- `(toKBytes t).wf = true`: the byte rope is always well-formed. -/
theorem toKBytes_wf (t : NBytes) : (t.toKBytes).wf = true :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toKBytes_wf t

/-- `(toKBytes t).len = t.toList.length`: length is preserved (always). -/
theorem toKBytes_len_eq (t : NBytes) :
    (t.toKBytes).len = t.toList.length :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toKBytes_len_eq t

/-- `(toKBytes t).toList = t.toList.map UInt8.ofNat`: denotation bridge (always). -/
theorem toKBytes_toList_eq (t : NBytes) :
    (t.toKBytes).toList = t.toList.map (fun b => UInt8.ofNat b) :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toKBytes_toList_eq t

/-- For well-formed `t`, `(toKBytes t).len = t.byteLen`. -/
theorem toKBytes_byteLen_eq {t : NBytes} (hwf : t.wf = true) :
    (t.toKBytes).len = t.byteLen := by
  rw [toKBytes_len_eq, NBytes.toList_length hwf]

/-! ## `ofKBytes` -/

/-- `(ofKBytes kb).wf = true`: the mirrored tree is always well-formed. -/
theorem wf_ofKBytes (kb : KBytes) : (NBytes.ofKBytes kb).wf = true :=
  Silmaril.Proofs.Prelude.NBytes.Binary.ofKBytes_wf kb

/-- `(ofKBytes kb).byteLen = kb.len`: byte length is preserved. -/
theorem byteLen_ofKBytes (kb : KBytes) :
    (NBytes.ofKBytes kb).byteLen = kb.len :=
  Silmaril.Proofs.Prelude.NBytes.Binary.ofKBytes_byteLen kb

/-! ## `flatByteBranch` -/

/-- `(flatByteBranch bs).wf = true`. -/
theorem wf_flatByteBranch (bs : List Nat) : (NBytes.flatByteBranch bs).wf = true :=
  Silmaril.Proofs.Prelude.NBytes.Binary.wf_flatByteBranch bs

/-- `(flatByteBranch bs).toList = bs.map (· % 256)`. -/
theorem toList_flatByteBranch (bs : List Nat) :
    (NBytes.flatByteBranch bs).toList = bs.map (· % 256) :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toList_flatByteBranch bs

/-- `(flatByteBranch bs).byteLen = bs.length`. -/
theorem byteLen_flatByteBranch (bs : List Nat) :
    (NBytes.flatByteBranch bs).byteLen = bs.length :=
  Silmaril.Proofs.Prelude.NBytes.Binary.byteLen_flatByteBranch bs

end Silmaril.NBytes
