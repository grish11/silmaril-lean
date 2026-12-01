module

public import Silmaril.Formats.Sqlite.File.PageLike.Defs
public import Silmaril.Formats.Sqlite.File.Thms
public import Silmaril.Formats.Sqlite.File.View.Materialize.Thms
import Silmaril.Prelude.Pages.Thms

/-! # SQLite page collection: framing theorems

## Roundtrip for `kbytesPageOfList`

`kbytesPageOfList_toList`: the LE-packed `KBytes` leaf decodes back to the
original byte list when `bs.length = n`.  Proof chain:
1. Use `KBytes.get?_eq` to relate `KBytes.byte` to `KBytes.toList`.
2. `KBytes.unpack_leVal` closes `unpack n (leVal bs) = bs`.
3. `PageLike.getElem_toList` connects the result to `PageLike.toList`.

## Framing equivalence for `Image.toPageColl`

`Image.toPageColl_size`: the collection has exactly `image.pageCount` pages.
Uses `PageColl.size_ofList` from `Silmaril.Prelude.Pages.Thms`.

`Image.toPageColl_get_toList`: for a valid page index k, the `KBytesPage` at
position k has `PageLike.toList` equal to the materialization of the view returned
by `Image.page? (k+1)`.
Uses `PageColl.toList_ofList` from `Silmaril.Prelude.Pages.Thms`.

`Image.toPageColl_get_get`: at the byte level, `PageLike.get` on
`toPageColl.toList[k]` at position `i` equals `(view.get? i.val).getD 0`.
Since `view.get? i.val` is always `some b` for `i.val < view.length`
(proved via `View.materialize_get?`), the fallback is never reached. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.File

open Silmaril Silmaril.Formats

-- -------------------------------------------------------------------------
-- Roundtrip: kbytesPageOfList
-- -------------------------------------------------------------------------

/-- `kbytesPageOfList` decodes back to the original byte list under `PageLike.toList`
when `bs.length = n`. -/
theorem kbytesPageOfList_toList (n : Nat) (bs : List UInt8) (hn : bs.length = n) :
    PageLike.toList (kbytesPageOfList n bs) = bs := by
  apply List.ext_getElem
  · rw [PageLike.length_toList]; exact hn.symm
  · intro i hi1 hi2
    have hfin : i < n := hn ▸ hi2
    -- Convert (toList p)[i] → get p ⟨i,hfin⟩ via getElem_toList (forward)
    rw [PageLike.getElem_toList (kbytesPageOfList n bs) ⟨i, hfin⟩]
    -- Unfold get for instKBytesPage: get p i = UInt8.ofNat (p.bytes.byte i.val)
    show UInt8.ofNat ((KBytes.leaf n (KBytes.leVal bs)).byte i) = bs[i]'hi2
    -- Use get?_eq bridge: (leaf n v).get? i = (leaf n v).toList[i]?
    -- and (leaf n v).toList = unpack n (leVal bs) = bs (by unpack_leVal)
    have hbs_toList : (KBytes.leaf n (KBytes.leVal bs)).toList = bs := by
      simp only [KBytes.toList]
      rw [hn.symm]
      exact KBytes.unpack_leVal bs
    have hget := KBytes.get?_eq (KBytes.leaf n (KBytes.leVal bs)) rfl i
    have hget2 : (KBytes.leaf n (KBytes.leVal bs)).get? i =
        some (UInt8.ofNat ((KBytes.leaf n (KBytes.leVal bs)).byte i)) := by
      simp [KBytes.get?, KBytes.len, hfin]
    rw [hget2, hbs_toList] at hget
    rw [List.getElem?_eq_getElem hi2] at hget
    exact Option.some.inj hget

/-- Byte `k` of `kbytesPageOfList n bs` equals `bs[k]` when `bs.length = n`. -/
theorem kbytesPageOfList_get (n : Nat) (bs : List UInt8) (hn : bs.length = n)
    (k : Fin n) :
    PageLike.get (kbytesPageOfList n bs) k = bs[k.val]'(hn ▸ k.isLt) := by
  -- Avoid dependent `rw [← getElem_toList]` (motive `fun _a => _a[k] = bs[k]` is ill-typed).
  -- Instead route through KBytes.get? (Option form, no dependent bound).
  have hk_n : k.val < n := k.isLt
  have hk_bs : k.val < bs.length := hn ▸ hk_n
  -- (1) KBytes.get? definition: leaf.get? k = some (get p k)
  have h_get? : (KBytes.leaf n (KBytes.leVal bs)).get? k.val =
      some (PageLike.get (kbytesPageOfList n bs) k) := by
    simp only [KBytes.get?, KBytes.len]
    split_ifs with h
    · rfl
    · exact absurd hk_n h
  -- (2) KBytes.get?_eq: .get? = .toList[·]? for well-formed trees
  rw [KBytes.get?_eq _ rfl k.val] at h_get?
  -- (3) KBytes.toList (leaf n (leVal bs)) = unpack n (leVal bs) = bs
  have htolist : (KBytes.leaf n (KBytes.leVal bs)).toList = bs := by
    simp only [KBytes.toList, hn.symm]; exact KBytes.unpack_leVal bs
  rw [htolist, List.getElem?_eq_getElem hk_bs] at h_get?
  exact (Option.some.inj h_get?).symm

-- -------------------------------------------------------------------------
-- Collection size
-- -------------------------------------------------------------------------

/-- The page collection has exactly `image.pageCount` pages. -/
theorem Image.toPageColl_size (image : Image) :
    image.toPageColl.size = image.pageCount := by
  simp only [Image.toPageColl]
  rw [PageColl.size_ofList, List.length_map, List.length_range]

-- -------------------------------------------------------------------------
-- Framing equivalence: collection ↔ View observation
-- -------------------------------------------------------------------------

/-- `View.get?` is always `some b` for in-range offsets.

Proved via `View.materialize_get?` and `List.getElem?_eq_getElem`. -/
private theorem View.get?_some_of_lt (view : View) (k : Nat) (hi : k < view.length) :
    ∃ b, view.get? k = some b := by
  have h_len : k < view.materialize.toList.length := by
    rw [Bytes.length_toList, View.materialize_length]; exact hi
  exact ⟨_, (View.materialize_get? view k hi).symm.trans
              (List.getElem?_eq_getElem h_len)⟩

/-- For collection index `k` with the matching `view` from `Image.page?`, the
`KBytesPage` at position `k` in `toPageColl` has `PageLike.toList` equal to the
materialized view bytes.

This is the key framing equivalence: the byte-tree representation of a page
agrees with the raw `ByteArray`-slice observation. -/
theorem Image.toPageColl_get_toList (image : Image) (k : Nat) (hk : k < image.pageCount)
    (view : View) (hv : image.page? (k + 1) = some view) :
    ∃ hk' : k < image.toPageColl.size,
    PageLike.toList (image.toPageColl.toList[k]'(by
        rw [KTokens.size_eq] at hk'; exact hk')) =
      view.materialize.toList := by
  have hsize : image.toPageColl.size = image.pageCount := Image.toPageColl_size image
  have hk' : k < image.toPageColl.size := hsize ▸ hk
  refine ⟨hk', ?_⟩
  simp only [Image.toPageColl, PageColl.toList_ofList, List.getElem_map,
             List.getElem_range]
  simp only [hv]
  -- Goal: PageLike.toList (kbytesPageOfList image.header.pageSize view.materialize.toList)
  --       = view.materialize.toList
  have hlen : view.materialize.toList.length = image.header.pageSize := by
    rw [Bytes.length_toList, View.materialize_length]
    exact (Image.page?_spec image (k + 1) view hv).2.2.2.2
  exact kbytesPageOfList_toList _ _ hlen

/-- At the byte level: `PageLike.get` on `toPageColl.toList[k]` at position `i`
equals the view byte at position `i.val`.

Since `view.length = image.header.pageSize` and `i : Fin image.header.pageSize`,
`view.get? i.val` is always `some b`, so `.getD 0` is never reached. -/
theorem Image.toPageColl_get_get (image : Image) (k : Nat) (hk : k < image.pageCount)
    (view : View) (hv : image.page? (k + 1) = some view)
    (i : Fin image.header.pageSize) :
    ∃ hk' : k < image.toPageColl.size,
    PageLike.get (image.toPageColl.toList[k]'(by rw [KTokens.size_eq] at hk'; exact hk')) i =
      (view.get? i.val).getD 0 := by
  obtain ⟨hk', hlist⟩ := Image.toPageColl_get_toList image k hk view hv
  refine ⟨hk', ?_⟩
  have hlen : view.length = image.header.pageSize :=
    (Image.page?_spec image (k + 1) view hv).2.2.2.2
  -- Avoid `hlen ▸ i.isLt`: `image.header.pageSize` appears in `i`'s type,
  -- so the ▸ motive `fun _a => i.val < _a` is rejected.
  have hi : i.val < view.length := by rw [hlen]; exact i.isLt
  obtain ⟨b, hb⟩ := View.get?_some_of_lt view i.val hi
  rw [hb, Option.getD_some]
  -- Goal: PageLike.get page i = b
  -- Avoid `rw [← getElem_toList]`: motive `fun _a => _a[i] = b` is ill-typed.
  -- Instead route through KBytes.get? (Option, no dependent bound).
  have hpage : k < image.toPageColl.toList.length := by rw [← KTokens.size_eq]; exact hk'
  -- hlist_page : PageLike.toList page = view.materialize.toList (proof-irrel of bounds)
  have hlist_page : PageLike.toList (image.toPageColl.toList[k]'hpage) =
      view.materialize.toList := hlist
  -- (1) KBytes.get? definition: page.bytes.get? i = some (get page i)
  have h_get? : (image.toPageColl.toList[k]'hpage).bytes.get? i.val =
      some (PageLike.get (image.toPageColl.toList[k]'hpage) i) := by
    simp only [KBytes.get?]
    split_ifs with h
    · rfl
    · exact absurd ((image.toPageColl.toList[k]'hpage).index_lt i) h
  -- (2) KBytes.get?_eq: .get? = .toList[·]?
  rw [KBytes.get?_eq _ (image.toPageColl.toList[k]'hpage).bytes_wf i.val] at h_get?
  -- (3) .bytes.toList = PageLike.toList page = view.materialize.toList
  have h_bytes_tolist : (image.toPageColl.toList[k]'hpage).bytes.toList =
      view.materialize.toList :=
    (KBytesPage.toList_eq_bytesToList (image.toPageColl.toList[k]'hpage)).symm.trans
      hlist_page
  rw [h_bytes_tolist] at h_get?
  -- h_get? : view.materialize.toList[i.val]? = some (get page i)
  have h_mat_len : i.val < view.materialize.toList.length := by
    rw [Bytes.length_toList, View.materialize_length, hlen]; exact i.isLt
  have hkey : view.materialize.toList[i.val]? = some b :=
    (View.materialize_get? view i.val hi).trans hb
  rw [List.getElem?_eq_getElem h_mat_len] at h_get? hkey
  rw [hkey] at h_get?
  exact (Option.some.inj h_get?).symm

-- -------------------------------------------------------------------------
-- Consequence: pageKBytesPage? agrees with toPageColl
-- -------------------------------------------------------------------------

/-- `Image.pageKBytesPage?` is `some` exactly when `Image.page?` is `some`. -/
theorem Image.pageKBytesPage?_isSome (image : Image) (number : Nat) :
    (image.pageKBytesPage? number).isSome = (image.page? number).isSome := by
  cases h : image.page? number with
  | none => simp [Image.pageKBytesPage?, h]
  | some v => simp [Image.pageKBytesPage?, h]

/-- For an in-range page, `pageKBytesPage?` has the same `PageLike.toList` as the
materialized view. -/
theorem Image.pageKBytesPage?_toList (image : Image) (number : Nat) (view : View)
    (hv : image.page? number = some view) :
    (image.pageKBytesPage? number).map PageLike.toList = some view.materialize.toList := by
  simp only [Image.pageKBytesPage?, hv]
  have hlen : view.materialize.toList.length = image.header.pageSize := by
    rw [Bytes.length_toList, View.materialize_length]
    exact (Image.page?_spec image number view hv).2.2.2.2
  exact congrArg some (kbytesPageOfList_toList _ _ hlen)

end Silmaril.Formats.Sqlite.File
