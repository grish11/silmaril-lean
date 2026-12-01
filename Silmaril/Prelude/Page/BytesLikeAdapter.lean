module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Bytes.Like

/-! # `BytesLike` instance for `PageLike`

Any `PageLike P n` is naturally `BytesLike`: the value `p` denotes exactly
the byte list `PageLike.toList p`.

```
instance instBytesLikePage [PageLike P n] : BytesLike P where
  denote p bs := bs = PageLike.toList p
```

## Policies that hold for all `PageLike` instances

- **`BytesLike.Functional`**: each page has exactly one byte spelling (its `toList`).
- **`BytesLike.Total`**: every page has a spelling (its `toList`), via `BytesToList`.
- **`BytesLike.BytesToList`**: `toByteList p = PageLike.toList p`.

## Policies that do NOT hold in general

- **`BytesLike.Injective`**: requires extensionality of `P` (`PageLike.Equiv p q → p = q`).
  Holds for `Fin n → UInt8` (by `funext`) and `SizedList n` (by subtype extensionality),
  but **not** for `KBytesPage n` — different tree structures may carry the same bytes.
  Provide extensional instances explicitly rather than adding a blanket instance here.
- **`BytesLike.Surjective`**: every list of length `n` would need a preimage. Not true
  in general.
-/

@[expose] public section

namespace Silmaril

universe u

/-- `PageLike P n` is naturally `BytesLike`: `p` spells exactly `toList p`. -/
instance instBytesLikePage {P : Type u} {n : Nat} [PageLike P n] : BytesLike P where
  denote p bs := bs = PageLike.toList p

namespace BytesLike

variable {P : Type u} {n : Nat} [PageLike P n]

/-- Each page has exactly one byte spelling. -/
instance instFunctionalPage : Functional P where
  functional _ _ _ h₁ h₂ := h₁.trans h₂.symm

/-- `toByteList p = PageLike.toList p`. Every page has exactly one spelling. -/
instance instBytesToListPage : BytesToList P where
  toByteList p := PageLike.toList p
  sound _ := rfl

/-- `BytesLike.Equiv p q ↔ PageLike.Equiv p q`:
both state that `p` and `q` carry the same bytes at every position. -/
theorem page_bytesLike_equiv_iff_page_equiv {p q : P} :
    @BytesLike.Equiv P instBytesLikePage p q ↔ PageLike.Equiv p q :=
  Iff.trans
    ⟨fun h => (h (PageLike.toList p)).mp rfl,
     fun h _bs => ⟨fun hbs => hbs.trans h, fun hbs => hbs.trans h.symm⟩⟩
    PageLike.equiv_iff_toList_eq.symm

end BytesLike

end Silmaril
