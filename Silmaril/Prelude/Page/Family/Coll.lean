module

public import Silmaril.Prelude.Page.Family.Thms
public import Silmaril.Prelude.Pages.Coll
public import Silmaril.Prelude.Pages.Thms

/-! # `PageSeq` as a `PageColl`, and `FramedKBytes` integration

## `PageSeq` → `PageColl`

Wires the count-indexed page sequence (`PageSeq Fam h c`) into the shared
`PageColl` interface from `Silmaril.Prelude.Pages.Coll`.

| `PageColl` field | `PageSeq` mapping |
|-----------------|------------------|
| `size s`        | `c` (the count field, O(1)) |
| `get? s i`      | `some (s.pages ⟨i, _⟩)` if `i < c`, else `none` (O(1)) |
| `toList s`      | `List.ofFn s.pages` (specification only) |
| `size_eq`       | `List.length_ofFn.symm` (term mode, no tactics) |
| `get?_eq`       | `(List.getElem?_ofFn ..).symm` (term mode, no tactics) |

The `List.ofFn` view is specification-only: `size` and `get?` go directly
through the `Fin`-indexed `pages` accessor without constructing a list.

## Denotation bridge

`PageSeq.toBytes` and the byte-flat view of `PageColl.toList` agree:
`s.toBytes = List.flatten ((PageColl.toList s).map PageLike.toList)`.

## `FramedKBytes` integration

`FramedKBytes (2^h)` splits a `KBytes` into pages of `2^h` bytes, stored
in a `KTokens (KBytesPage (2^h))`.  `PageSeq.ofFramed` constructs a
count-indexed `PageSeq` from such a framing (count = `PageColl.size f.pages`)
and `PageSeq.ofFramed_toBytes` proves the flat denotations agree:

```
(PageSeq.ofFramed h f).toBytes
  = List.flatten ((PageColl.toList f.pages).map PageLike.toList)
```

This exercises the actual `FramedKBytes` byte path through a count-indexed
`PageSeq` without duplicating the slicer, padding, or unframe logic from
`Silmaril.Prelude.Pages`.

## Naming note

The section variable for the page family is `Fam : Nat → Type u` (not `P`),
to avoid shadowing the class parameter `P : Type v` of `PageColl (C P n)` at
every projection call site.
-/

@[expose] public section

namespace Silmaril

universe u
-- `Fam` avoids shadowing `PageColl`'s class parameter `P : Type v`.
variable {Fam : Nat → Type u} [PageFamily Fam] {h c : Nat}

/-! ## `PageColl` instance for `PageSeq` -/

/-- `PageSeq Fam h c` is a `PageColl` with page type `Fam h` and page size `2^h`.

`size` returns the count `c` directly (O(1)); `get?` indexes directly via
`Fin`-bounded `pages` (O(1)).  `toList` is `List.ofFn` (specification-only).
Laws hold by term-mode `.symm` proofs on `List.length_ofFn` /
`List.getElem?_ofFn`; no tactics in the instance body. -/
instance instPageCollPageSeq : PageColl (PageSeq Fam h c) (Fam h) (2^h) where
  size _ := c
  get? s i := if hlt : i < c then some (s.pages ⟨i, hlt⟩) else none
  toList s := List.ofFn s.pages
  size_eq s := List.length_ofFn.symm
  get?_eq s i := (List.getElem?_ofFn s.pages i).symm

/-! ## Structural agreement theorems -/

/-- The page count in `PageColl` equals the count field (holds definitionally). -/
theorem PageSeq.coll_size_eq (s : PageSeq Fam h c) :
    PageColl.size s = c := rfl

/-- `PageColl.toList` for a `PageSeq` is `List.ofFn` of its pages. -/
theorem PageSeq.coll_toList_eq (s : PageSeq Fam h c) :
    PageColl.toList s = List.ofFn s.pages := rfl

/-- **Order agreement**: `PageColl.get?` at any in-bounds index returns the page.

For `i < c`, `get? s i = some (s.pages ⟨i, hi⟩)`.
This is the pointwise bridge between `PageColl.get?` and `PageSeq.pages`. -/
theorem PageSeq.coll_get?_eq (s : PageSeq Fam h c) {i : Nat} (hi : i < c) :
    PageColl.get? s i = some (s.pages ⟨i, hi⟩) := dite_eq_left hi

/-! ## Denotation bridge theorems -/

/-- **Denotation bridge**: `PageSeq.toBytes` equals the flat join of per-page
byte lists in `PageColl.toList` order.

Connects the flatness theorem `PageSeq.length_toBytes` and read-agreement
`PageSeq.get_eq_toBytes` (from `Thms`) to consumers that reason about
`PageColl`-structured collections. -/
theorem PageSeq.toBytes_eq_coll_flatten (s : PageSeq Fam h c) :
    s.toBytes = List.flatten ((PageColl.toList s).map PageLike.toList) := by
  simp [PageSeq.toBytes, PageSeq.coll_toList_eq, List.map_ofFn]

/-- **Framing length**: the flat byte count equals `PageColl.size s * 2^h`. -/
theorem PageSeq.toBytes_length_coll (s : PageSeq Fam h c) :
    s.toBytes.length = PageColl.size s * 2^h := by
  rw [PageSeq.length_toBytes, PageSeq.coll_size_eq]

/-! ## `FramedKBytes` integration -/

/-- The KBytesPage family: each height `k` corresponds to `KBytesPage (2^k)`.

This instance makes `PageSeq (fun k => KBytesPage (2^k)) h c` well-typed:
the page type at height `h` is `KBytesPage (2^h)`, which is `PageLike` with
exactly `2^h` bytes. -/
instance instPageFamilyKBytesPage : PageFamily (fun k => KBytesPage (2^k)) where
  inst k := (inferInstance : PageLike (KBytesPage (2^k)) (2^k))

/-- Construct a count-indexed `PageSeq` from a `FramedKBytes (2^h)`.

The count comes from `KTokens.size f.pages` (the number of pages in the
framing), and each page is taken from the framing's `KTokens` list view.
This constructor does **not** re-frame, re-pad, or slice; it only repackages
the existing pages into a `PageSeq` accessor. -/
def PageSeq.ofFramed (h : Nat) (f : FramedKBytes (2^h)) :
    PageSeq (fun k => KBytesPage (2^k)) h (KTokens.size f.pages) where
  pages := fun i =>
    (KTokens.toList f.pages)[i.val]'
      (Nat.lt_of_lt_of_eq i.isLt (KTokens.size_eq f.pages))

/-- The page count of `PageSeq.ofFramed h f` equals `KTokens.size f.pages`. -/
theorem PageSeq.ofFramed_size (h : Nat) (f : FramedKBytes (2^h)) :
    PageColl.size (PageSeq.ofFramed h f) = KTokens.size f.pages := rfl

/-- **Denotation agreement**: the flat byte denotation of `PageSeq.ofFramed h f`
equals the flat join of per-page bytes from the framing, in page order.

This is the checked integration between the Family module's `PageSeq.toBytes`
and the `FramedKBytes` byte stream: both flatten the same pages in the same
order, so the byte contents agree exactly. No slicer, padding, or unframe
logic is duplicated here — `FramedKBytes.round_trip` already covers the
round-trip back to the original `KBytes`. -/
theorem PageSeq.ofFramed_toBytes (h : Nat) (f : FramedKBytes (2^h)) :
    (PageSeq.ofFramed h f).toBytes =
        List.flatten ((KTokens.toList f.pages).map PageLike.toList) := by
  rw [toBytes_eq_coll_flatten, coll_toList_eq]
  simp only [PageSeq.ofFramed]
  congr 1
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_map, KTokens.size_eq]
  · intro i hi1 hi2
    simp [List.getElem_ofFn, List.getElem_map]

/-- **Framing length via PageSeq**: the byte count of `PageSeq.ofFramed h f`
equals `KTokens.size f.pages * 2^h`.

Connects `FramedKBytes`'s page count to the Family module's flat byte-length
formula `c * 2^h`. -/
theorem PageSeq.ofFramed_toBytes_length (h : Nat) (f : FramedKBytes (2^h)) :
    (PageSeq.ofFramed h f).toBytes.length = KTokens.size f.pages * 2^h := by
  rw [PageSeq.length_toBytes, ofFramed_size]

end Silmaril
