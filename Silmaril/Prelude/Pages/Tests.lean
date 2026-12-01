module

import Silmaril.Prelude.Pages.Thms

/-! # Page framing: kernel tests

Kernel-checked tests using `decide +kernel`. All examples use small concrete `KBytes`
trees so the kernel can evaluate the assertions quickly.

Test coverage:
* Exact-aligned framing (9 bytes, 3-byte pages)
* Padded framing (10 bytes, 3-byte pages)
* Empty input (0 bytes)
* Original trailing zero (preserved, not confused with padding)
* Page boundary: bytes at the boundary between two pages
* Single-byte pages
-/

namespace Silmaril.Pages.Tests

open Silmaril

/-! ## Helpers: build small KBytes from byte lists -/

-- A 9-byte sequence [1,2,3,4,5,6,7,8,9]
-- Packed little-endian into a leaf: 1 + 2*256 + 3*256^2 + ... + 9*256^8
private def bytes9 : KBytes :=
  KBytes.leaf 9 (1 + 2*256 + 3*256^2 + 4*256^3 + 5*256^4 + 6*256^5 + 7*256^6 + 8*256^7 + 9*256^8)

example : bytes9.wf = true := by decide

private def bytes9_wf : bytes9.wf = true := by decide

-- Frame 9 bytes into 3-byte pages (exact alignment)
private def frame9by3 := KBytes.frame bytes9 bytes9_wf 3 (by decide)

-- 3 pages exactly
example : frame9by3.pages.size = 3 := by decide +kernel

-- Page 0 = [1,2,3]
example : (frame9by3.pages.toList[0]'(by decide +kernel)).toList = [1,2,3] := by decide +kernel

-- Page 1 = [4,5,6]
example : (frame9by3.pages.toList[1]'(by decide +kernel)).toList = [4,5,6] := by decide +kernel

-- Page 2 = [7,8,9]
example : (frame9by3.pages.toList[2]'(by decide +kernel)).toList = [7,8,9] := by decide +kernel

-- Logical length is 9
example : frame9by3.logicalLen = 9 := by decide +kernel

-- No padding: capacity = logical length
example : frame9by3.pages.size * 3 = frame9by3.logicalLen := by decide +kernel

/-! ## Padded framing: 10 bytes, 3-byte pages -/

-- A 10-byte sequence [1,2,3,4,5,6,7,8,9,10]
private def bytes10 : KBytes :=
  KBytes.leaf 10 (1 + 2*256 + 3*256^2 + 4*256^3 + 5*256^4 + 6*256^5 + 7*256^6 + 8*256^7 +
    9*256^8 + 10*256^9)

private def bytes10_wf : bytes10.wf = true := by decide

private def frame10by3 := KBytes.frame bytes10 bytes10_wf 3 (by decide)

-- 4 pages (3 full + 1 padded)
example : frame10by3.pages.size = 4 := by decide +kernel

-- Page 0 = [1,2,3]
example : (frame10by3.pages.toList[0]'(by decide +kernel)).toList = [1,2,3] := by decide +kernel

-- Page 3 = [10, 0, 0]  (last byte then 2 padding zeros)
example : (frame10by3.pages.toList[3]'(by decide +kernel)).toList = [10, 0, 0] := by decide +kernel

-- Logical length is 10, capacity is 12
example : frame10by3.logicalLen = 10 := by decide +kernel
example : frame10by3.pages.size * 3 = 12 := by decide +kernel

/-! ## Empty input -/

private def bytesEmpty : KBytes := KBytes.empty

private def bytesEmpty_wf : bytesEmpty.wf = true := by decide

private def frameEmpty := KBytes.frame bytesEmpty bytesEmpty_wf 4 (by decide)

-- 0 pages for empty input
example : frameEmpty.pages.size = 0 := by decide +kernel
example : frameEmpty.logicalLen = 0 := by decide +kernel

/-! ## Original trailing zero (round-trip, not confused with padding) -/

-- [1,2,3, 0] — 4 bytes, the last is a real zero
-- Framed into 2-byte pages: page 0 = [1,2], page 1 = [3,0]
-- The zero in page 1 is real data, not padding
private def bytesTrailingZero : KBytes :=
  KBytes.leaf 4 (1 + 2*256 + 3*256^2 + 0*256^3)

private def bytesTrailingZero_wf : bytesTrailingZero.wf = true := by decide

private def frameTrailing := KBytes.frame bytesTrailingZero bytesTrailingZero_wf 2 (by decide)

-- 2 pages (exact alignment)
example : frameTrailing.pages.size = 2 := by decide +kernel

-- Page 0 = [1,2]
example : (frameTrailing.pages.toList[0]'(by decide +kernel)).toList = [1, 2] := by decide +kernel

-- Page 1 = [3,0] — the 0 is from the original data
example : (frameTrailing.pages.toList[1]'(by decide +kernel)).toList = [3, 0] := by decide +kernel

-- No padding: exact alignment
example : frameTrailing.pages.size * 2 = frameTrailing.logicalLen := by decide +kernel

/-! ## Single-byte pages -/

-- [0x41, 0x42, 0x43] = "ABC"
private def bytesABC : KBytes :=
  KBytes.leaf 3 (0x41 + 0x42*256 + 0x43*256^2)

private def bytesABC_wf : bytesABC.wf = true := by decide

private def frameABC1 := KBytes.frame bytesABC bytesABC_wf 1 (by decide)

-- 3 pages of 1 byte each
example : frameABC1.pages.size = 3 := by decide +kernel
example : (frameABC1.pages.toList[0]'(by decide +kernel)).toList = [0x41] := by decide +kernel
example : (frameABC1.pages.toList[2]'(by decide +kernel)).toList = [0x43] := by decide +kernel

/-! ## KPage get/set correctness -/

private def pg3 : KPage 3 :=
  ⟨KBytes.leaf 3 (1 + 2*256 + 3*256^2), by decide, by decide⟩

-- page_get reads the right bytes
example : pg3.page_get ⟨0, by decide⟩ = 1 := by decide +kernel
example : pg3.page_get ⟨1, by decide⟩ = 2 := by decide +kernel
example : pg3.page_get ⟨2, by decide⟩ = 3 := by decide +kernel

-- page_set changes the right byte
example : (pg3.page_set ⟨1, by decide⟩ 99).page_get ⟨1, by decide⟩ = 99 := by decide +kernel
-- other bytes unchanged
example : (pg3.page_set ⟨1, by decide⟩ 99).page_get ⟨0, by decide⟩ = 1 := by decide +kernel
example : (pg3.page_set ⟨1, by decide⟩ 99).page_get ⟨2, by decide⟩ = 3 := by decide +kernel

end Silmaril.Pages.Tests
