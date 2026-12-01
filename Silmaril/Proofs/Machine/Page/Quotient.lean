module

public import Silmaril.Machine.Page.Thms
public import Silmaril.Machine.PageData.Defs
import Mathlib.Logic.Equiv.Basic

/-! # Proofs: `Page.Equiv`, `PageQ`, `PageVal.toPage`, round-trips, and `PageQ ≃ PageVal`

Implementation module.  Public API is re-exported by `Silmaril.Machine.Page.Quotient`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril Silmaril.Machine.Page Silmaril.Machine.PageData

/-! ## Arithmetic helpers -/

/-- `2^h < 2^(h+1)` — left-half indices are strictly in-bounds for the next level. -/
private lemma two_pow_lt_succ (h : Nat) : 2^h < 2^(h+1) :=
  Nat.pow_lt_pow_right (by norm_num) (Nat.lt.base h)

/-- `i < 2^h` → `i + 2^h < 2^(h+1)` — right-half offset fits in the parent. -/
private lemma add_lt_two_pow_succ {h i : Nat} (hi : i < 2^h) : i + 2^h < 2^(h+1) := by
  linarith [show 2^(h+1) = 2 * 2^h from by ring]

/-- `2^h ≤ i < 2^(h+1)` → `i - 2^h < 2^h`. -/
private lemma sub_lt_of_ge_pow {h i : Nat} (hge : 2^h ≤ i) (hlt : i < 2^(h+1)) : i - 2^h < 2^h := by
  linarith [show 2^(h+1) = 2 * 2^h from by ring]

/-! ## Constructive compressing encoder: `PageVal.toPage` -/

/-- Encode a byte function `Fin (2^h) → UInt8` as a compressed `Page h`.
Recursively splits the function into left and right halves, then calls `mkBranch`
which collapses two equal `uniform b` halves back to `uniform b`.

**Cost**: O(2^h) operations in the dense case; a constant-valued function yields
`uniform b` after `h` levels of collapse. -/
def PageVal.toPage : {h : Nat} → PageVal (2^h) → Page h
  | 0,     f => Page.uniform (f ⟨0, by norm_num⟩)
  | h + 1, f =>
    Page.mkBranch
      (PageVal.toPage (fun (i : Fin (2^h)) => f ⟨i.val,       Nat.lt_trans i.isLt (two_pow_lt_succ h)⟩))
      (PageVal.toPage (fun (i : Fin (2^h)) => f ⟨i.val + 2^h, add_lt_two_pow_succ i.isLt⟩))

/-! ## Core read lemma -/

/-- `(PageVal.toPage f).read i = f ⟨i, hi⟩` for any `i < 2^h`.
Proved by induction on `h` using `read_uniform`, `read_mkBranch_left`, `read_mkBranch_right`. -/
private theorem toPage_read : ∀ {h : Nat} (f : PageVal (2^h)) (i : Nat), i < 2^h →
    (PageVal.toPage f).read i = f ⟨i, ‹_›⟩ := by
  intro h
  induction h with
  | zero =>
    intro f i hi
    have : i = 0 := by omega
    subst this
    simp only [PageVal.toPage]
    exact read_uniform _ 0
  | succ h ih =>
    intro f i hi
    simp only [PageVal.toPage]
    by_cases hlt : i < 2^h
    · rw [read_mkBranch_left _ _ _ hlt]
      have := ih (fun j => f ⟨j.val, Nat.lt_trans j.isLt (two_pow_lt_succ h)⟩) i hlt
      convert this using 2
      exact Fin.ext rfl
    · have hge  : 2^h ≤ i         := Nat.le_of_not_lt hlt
      have hsub : i - 2^h < 2^h   := sub_lt_of_ge_pow hge hi
      rw [read_mkBranch_right _ _ _ hge]
      have := ih (fun j => f ⟨j.val + 2^h, add_lt_two_pow_succ j.isLt⟩) (i - 2^h) hsub
      convert this using 2
      exact Fin.ext (by omega)

/-! ## `Page.Equiv`: read-pointwise semantic equality -/

/-- Two pages are **semantically equivalent** when they read identically at every index.
This is the read-pointwise congruence relation on `Page h`, induced by `readFin`.

This is weaker than structural equality (`Eq`): `mkBranch (uniform b) (uniform b)`
and `uniform b` are `Equiv`-related but not `Eq`. -/
def Page.Equiv {h : Nat} (p q : Page h) : Prop :=
  ∀ i : Fin (2^h), p.readFin i = q.readFin i

theorem Page.Equiv.refl {h : Nat} (p : Page h) : Page.Equiv p p :=
  fun _ => rfl

theorem Page.Equiv.symm {h : Nat} {p q : Page h} (hpq : Page.Equiv p q) : Page.Equiv q p :=
  fun i => (hpq i).symm

theorem Page.Equiv.trans {h : Nat} {p q r : Page h}
    (hpq : Page.Equiv p q) (hqr : Page.Equiv q r) : Page.Equiv p r :=
  fun i => (hpq i).trans (hqr i)

/-! ## Named Setoid -/

/-- The named read-pointwise Setoid on `Page h`.
Not a global `@[instance]`; bring into scope with `haveI := pageSetoid h` or use
`@Quotient.mk (pageSetoid h)` / `@Quotient.lift (pageSetoid h)` explicitly. -/
def pageSetoid (h : Nat) : Setoid (Page h) where
  r     := Page.Equiv
  iseqv := ⟨Page.Equiv.refl, Page.Equiv.symm, Page.Equiv.trans⟩

/-! ## Quotient type -/

/-- `PageQ h` is the quotient of `Page h` by read-pointwise equivalence.
Two pages represent the same element of `PageQ h` iff they read identically at
every byte index. -/
def PageQ (h : Nat) : Type := Quotient (pageSetoid h)

/-! ## `Page.toPageVal`: tree → function -/

/-- Convert a compressed page to its denotational `PageVal` (flat byte function).
`Page.toPageVal p = p.readFin`. Injective on `PageQ h` (two pages mapping to the
same function are `Equiv`-related). -/
def Page.toPageVal {h : Nat} (p : Page h) : PageVal (2^h) := p.readFin

/-! ## Round-trip theorems -/

/-- `toPageVal ∘ toPage = id`: compressing then reading recovers the original function. -/
theorem toPageVal_toPage {h : Nat} (f : PageVal (2^h)) :
    Page.toPageVal (PageVal.toPage f) = f := by
  ext i
  simp only [Page.toPageVal, Page.readFin]
  exact toPage_read f i.val i.isLt

/-- `toPage ∘ toPageVal ≈ id` up to `Page.Equiv`:
compressing then decompressing yields a semantically equivalent page. -/
theorem toPage_toPageVal_equiv {h : Nat} (p : Page h) :
    Page.Equiv p (PageVal.toPage (Page.toPageVal p)) :=
  fun i => by
    simp only [Page.toPageVal, Page.readFin]
    exact (congr_fun (toPageVal_toPage p.readFin) i).symm

/-! ## Update congruence -/

/-- `updateFin` respects `Page.Equiv`: updating equivalent pages at the same index
with the same byte produces equivalent results.
This is the well-definedness witness for lifting `PageLike.set` to `PageQ`. -/
theorem updateFin_congr {h : Nat} {p q : Page h} (i : Fin (2^h)) (b : UInt8)
    (heq : Page.Equiv p q) : Page.Equiv (p.updateFin i b) (q.updateFin i b) := by
  intro j
  show (p.update i.val b).read j.val = (q.update i.val b).read j.val
  by_cases hne : i.val = j.val
  · subst hne
    rw [read_update_eq _ _ i.isLt, read_update_eq _ _ i.isLt]
  · rw [read_update_ne _ i.val j.val i.isLt j.isLt hne,
        read_update_ne _ i.val j.val i.isLt j.isLt hne]
    exact heq j

/-! ## `PageQ h ≃ PageVal (2^h)` -/

/-- `PageQ h` is in bijection with `PageVal (2^h) = Fin (2^h) → UInt8`.

Forward: `Quotient.lift Page.toPageVal` — well-defined because `Page.Equiv p q` implies
`p.readFin = q.readFin` pointwise.

Backward: `Quotient.mk ∘ PageVal.toPage` — the constructive compressing encoder.

Left inverse: `toPage_toPageVal_equiv` — round-trip up to `Equiv`, lifts to quotient equality
via `Quotient.sound`.

Right inverse: `toPageVal_toPage` — exact function equality. -/
def pageQEquivPageVal (h : Nat) : PageQ h ≃ PageVal (2^h) where
  toFun    := Quotient.lift Page.toPageVal (fun _ _ heq => funext heq)
  invFun f := Quotient.mk (pageSetoid h) (PageVal.toPage f)
  left_inv  := Quotient.ind (fun p =>
    Quotient.sound (Page.Equiv.symm (toPage_toPageVal_equiv p)))
  right_inv := toPageVal_toPage

end Silmaril.Proofs.Machine.Page
