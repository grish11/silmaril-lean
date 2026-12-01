module

public import Silmaril.Prelude.Bytes.Like
public import Silmaril.Prelude.Bytes.Write.Thms
public import Silmaril.Prelude.Tokens.Thms

/-! # Page-structured collections and KBytes framing

A **page** is a fixed-size byte buffer of size `n`. `KPage n` holds `n` bytes as a
well-formed `KBytes` tree; `PageColl n` is a left-balanced sequence of pages
(`KTokens (KPage n)`).

`PageLike` is the generic typeclass: `page_get p i` reads byte `i ∈ Fin n` and
`page_set p i v` returns a copy with byte `i` replaced. `KPage n` is the canonical
instance; `page_set` rebuilds the page as
`slice 0 i ++ leaf 1 v ++ slice (i+1) (n-i-1)`.

## Framing KBytes into pages

`KBytes.frame b hb n hn` splits a well-formed `KBytes` into `⌈b.len / n⌉` pages of
exactly `n` bytes each. Full pages use `KBytes.slice` (no byte decoding). The last
page, when `b.len % n ≠ 0`, is padded with zero bytes from `KBytes.zeros`.

**Traversal cost**: `slice` builds ropes sharing untouched subtrees; no bytes are
decoded at frame time. Bytes are forced when `KPage.toList`, `KPage.page_get`, or
`KBytes.read` is called.

## Zero-page policy

Framing requires `0 < n`. With `n = 0` the hypothesis `hn : 0 < 0` is unprovable.

## Exact alignment

When `n ∣ b.len` there is no partial page and `pages.size * n = b.len`. Trailing zero
bytes in `b` are real bytes, not padding; they round-trip correctly.

## Bridge for compressed page trees (task 135bb171)

`PageLike` and `LawfulPageLike` are the typed bridge: a compressed page tree supplies
its own `PageLike` instance and shares the lawful get/set framework here.
-/

@[expose] public section

namespace Silmaril

universe u

/-! ## PageLike: generic interface for fixed-size byte buffers -/

/-- A type `P` whose values are fixed-size byte buffers of exactly `n` bytes.
No laws are mandated here; see `LawfulPageLike` for the standard store laws. -/
class PageLike (P : Type u) (n : outParam Nat) where
  /-- Read the byte at position `i ∈ Fin n`. -/
  page_get : P → Fin n → UInt8
  /-- Return a copy with byte at position `i` replaced by `v`. -/
  page_set : P → Fin n → UInt8 → P

/-- Standard store laws for `PageLike` at the byte-list level.
`set_get_toList` is stated at list level (not structural) since implementations may
use rope-shaped trees where structural equality is too strong. -/
class LawfulPageLike (P : Type u) (n : outParam Nat) [PageLike P n] [BytesLike P] : Prop where
  /-- Reading back a written byte returns the written value. -/
  get_set : ∀ (p : P) (i : Fin n) (v : UInt8),
      PageLike.page_get (PageLike.page_set p i v) i = v
  /-- Writing does not affect unrelated indices. -/
  get_set_ne : ∀ (p : P) (i j : Fin n) (v : UInt8), i ≠ j →
      PageLike.page_get (PageLike.page_set p j v) i = PageLike.page_get p i
  /-- Writing the current value leaves the byte contents unchanged. -/
  set_get_toList : ∀ (p : P) (bs : List UInt8), BytesLike.denote p bs →
      ∀ (i : Fin n), BytesLike.denote (PageLike.page_set p i (PageLike.page_get p i)) bs

/-! ## KPage: a KBytes of exactly n bytes -/

/-- A `KBytes` tree with exactly `n` bytes and a correct length cache. -/
structure KPage (n : Nat) where
  /-- The underlying byte tree. -/
  val : KBytes
  /-- The byte tree is well-formed. -/
  wf : val.wf = true
  /-- The tree has exactly `n` bytes. -/
  len_eq : val.len = n

namespace KPage

variable {n : Nat}

/-- The bytes of the page, in order. -/
def toList (p : KPage n) : List UInt8 := p.val.toList

/-- The all-zero page of size `n`. -/
def zeros (n : Nat) : KPage n := ⟨KBytes.zeros n, rfl, rfl⟩

/-- Read the byte at position `i`. Byte materialization cost: one `KBytes.byte` call. -/
def page_get (p : KPage n) (i : Fin n) : UInt8 :=
  UInt8.ofNat (p.val.byte i.val)

/-- Return a copy with byte `i` replaced by `v`.
No bytes decoded: slice builds a rope; bytes are only forced when `toList`/`read` is called. -/
def page_set (p : KPage n) (i : Fin n) (v : UInt8) : KPage n :=
  let left  := p.val.slice 0 i.val
  let mid   : KBytes := .leaf 1 v.toNat
  let right := p.val.slice (i.val + 1) (n - i.val - 1)
  have h_lw : left.wf = true :=
    KBytes.wf_slice p.val 0 i.val p.wf (by rw [p.len_eq]; omega)
  have h_rw : right.wf = true :=
    KBytes.wf_slice p.val (i.val + 1) (n - i.val - 1) p.wf (by rw [p.len_eq]; omega)
  ⟨(left ++ mid) ++ right,
   KBytes.wf_append (KBytes.wf_append h_lw rfl) h_rw,
   by
     have hl : left.len = i.val := KBytes.len_slice p.val 0 i.val
     have hr : right.len = n - i.val - 1 := KBytes.len_slice p.val (i.val + 1) (n - i.val - 1)
     change left.len + 1 + right.len = n
     omega⟩

instance : PageLike (KPage n) n where
  page_get := page_get
  page_set := page_set

end KPage

/-! ## PageColl: left-balanced sequence of pages -/

/-- A left-balanced sequence of pages of size `n`. Backed by `KTokens (KPage n)`.
`size`, `get?`, `toList`, `ofList` are inherited from `KTokens`. -/
abbrev PageColl (n : Nat) := KTokens (KPage n)

/-! ## FramedKBytes: a KBytes split into pages -/

/-- A `KBytes` split into fixed-size pages of `n` bytes each. -/
structure FramedKBytes (n : Nat) where
  /-- The page collection; each page has exactly `n` bytes. -/
  pages : PageColl n
  /-- The original byte count before framing. -/
  logicalLen : Nat
  /-- Logical length ≤ capacity. -/
  logicalLen_le : logicalLen ≤ pages.size * n

/-! ## KBytes.frame: split into pages -/

namespace KBytes

/-- Build full pages from `b` starting at byte offset `off`, up to `fuel` pages.
Stops when `off + n > b.len` (no more full pages). -/
def frameFullAux (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    Nat → Nat → List (KPage n)
  | 0, _ => []
  | fuel + 1, off =>
    if h : off + n ≤ b.len then
      ⟨b.slice off n, KBytes.wf_slice b off n hb h, KBytes.len_slice b off n⟩
        :: frameFullAux b hb n hn fuel (off + n)
    else []

/-- Frame a well-formed `KBytes` into pages of size `n ≥ 1`.
Full pages use `KBytes.slice` (no byte decoding at frame time). The last partial page,
when `b.len % n ≠ 0`, is padded with `KBytes.zeros` to reach `n` bytes. -/
def frame (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) : FramedKBytes n :=
  let numFull := b.len / n
  let tailLen := b.len % n
  let fullList := frameFullAux b hb n hn numFull 0
  -- Key invariant for fullList: length = numFull
  have h_full_len : fullList.length = numFull := by
    unfold_let fullList
    suffices ∀ k off : Nat, off + k * n ≤ b.len →
        (frameFullAux b hb n hn k off).length = k by
      exact this numFull 0 (by simp; exact Nat.div_mul_le_self b.len n)
    intro k; induction k with
    | zero => simp [frameFullAux]
    | succ k ih =>
      intro off h
      simp only [frameFullAux, if_pos (show off + n ≤ b.len by omega),
        List.length_cons, ih (off + n) (by omega)]
  let pageList : List (KPage n) :=
    if htail : tailLen = 0 then
      fullList
    else
      -- Last page: tailLen real bytes + (n - tailLen) zeros
      let off      := numFull * n
      let tailSl   := b.slice off tailLen
      have h_tbd   : off + tailLen ≤ b.len := by
        have := Nat.div_add_mod b.len n; omega
      have h_tlt   : tailLen < n := Nat.mod_lt b.len hn
      let lastPage : KPage n :=
        ⟨tailSl ++ KBytes.zeros (n - tailLen),
         KBytes.wf_append (KBytes.wf_slice b off tailLen hb h_tbd) rfl,
         by
           have := KBytes.len_slice b off tailLen
           change tailSl.len + (n - tailLen) = n
           simp only [KBytes.len_slice, KBytes.zeros, KBytes.len]
           omega⟩
      fullList ++ [lastPage]
  have h_pages_size : (KTokens.ofList pageList).size = pageList.length := by
    rw [KTokens.size_eq, KTokens.toList_ofList]
  ⟨KTokens.ofList pageList, b.len,
   by
     rw [h_pages_size]
     by_cases htail : tailLen = 0
     · simp only [htail, ↓reduceDIte]
       rw [h_full_len]
       have := Nat.div_add_mod b.len n
       omega
     · simp only [htail, ↓reduceDIte]
       rw [List.length_append, List.length_singleton, h_full_len]
       have := Nat.div_add_mod b.len n
       have := Nat.mod_lt b.len hn
       omega⟩

end KBytes

end Silmaril
