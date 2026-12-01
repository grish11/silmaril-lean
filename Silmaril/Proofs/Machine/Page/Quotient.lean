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

/-- `0 < 2^h` for all heights. -/
private lemma two_pow_pos (h : Nat) : 0 < 2^h := by
  induction h with
  | zero      => decide
  | succ h ih => exact Nat.mul_pos (by decide) ih

/-- `2^h < 2^(h+1)` — left-half indices fit strictly in the parent. -/
private lemma two_pow_lt_succ (h : Nat) : 2^h < 2^(h+1) := by
  have heq : 2^(h+1) = 2^h + 2^h := by ring
  linarith [two_pow_pos h]

/-- `i < 2^h → i + 2^h < 2^(h+1)` — right-half offset fits in the parent. -/
private lemma add_lt_two_pow_succ {h i : Nat} (hi : i < 2^h) : i + 2^h < 2^(h+1) := by
  have heq : 2^(h+1) = 2^h + 2^h := by ring
  linarith

/-- `2^h ≤ i < 2^(h+1) → i - 2^h < 2^h`. -/
private lemma sub_lt_of_ge_pow {h i : Nat} (hge : 2^h ≤ i) (hlt : i < 2^(h+1)) : i - 2^h < 2^h := by
  have heq : 2^(h+1) = 2^h + 2^h := by ring
  omega

/-! ## Constructive compressing encoder: `PageVal.toPage` -/

/-- Encode a byte function `Fin (2^h) → UInt8` as a compressed `Page h`.
Recursively splits the function into left and right halves, then calls `mkBranch`
which collapses two equal `uniform b` halves back to `uniform b`. -/
def PageVal.toPage : {h : Nat} → PageVal (2^h) → Page h
  | 0,     f => Page.uniform (f ⟨0, by decide⟩)
  | h + 1, f =>
    Page.mkBranch
      (PageVal.toPage (fun (i : Fin (2^h)) => f ⟨i.val,       Nat.lt_trans i.isLt (two_pow_lt_succ h)⟩))
      (PageVal.toPage (fun (i : Fin (2^h)) => f ⟨i.val + 2^h, add_lt_two_pow_succ i.isLt⟩))

/-! ## Core read lemma -/

/-- `(PageVal.toPage f).read i = f ⟨i, hi⟩` for any `i < 2^h`.
Proved by induction on `h`. -/
private theorem toPage_read : ∀ {h : Nat} (f : PageVal (2^h)) (i : Nat) (hi : i < 2^h),
    (PageVal.toPage f).read i = f ⟨i, hi⟩ := by
  intro h
  induction h with
  | zero =>
    intro f i hi
    have hiz : i = 0 := by omega
    subst hiz
    show (Page.uniform (f ⟨0, by decide⟩)).read 0 = f ⟨0, hi⟩
    rw [read_uniform]
    exact congrArg f (Fin.ext rfl)
  | succ h ih =>
    intro f i hi
    simp only [PageVal.toPage]
    by_cases hlt : i < 2^h
    · -- left half: index i < 2^h, descend into mkBranch left child
      rw [read_mkBranch_left _ _ _ hlt,
          ih (fun j => f ⟨j.val, Nat.lt_trans j.isLt (two_pow_lt_succ h)⟩) i hlt]
      exact congrArg f (Fin.ext rfl)
    · -- right half: 2^h ≤ i < 2^(h+1), descend into right child
      have hge  : 2^h ≤ i         := Nat.le_of_not_lt hlt
      have hsub : i - 2^h < 2^h   := sub_lt_of_ge_pow hge hi
      rw [read_mkBranch_right _ _ _ hge,
          ih (fun j => f ⟨j.val + 2^h, add_lt_two_pow_succ j.isLt⟩) (i - 2^h) hsub]
      exact congrArg f (Fin.ext (by omega))

/-! ## `Page.Equiv`: read-pointwise semantic equality -/

/-- Two pages are **semantically equivalent** when they read identically at every index.

Weaker than structural equality (`Eq`): `mkBranch (uniform b) (uniform b)` and
`uniform b` are `Equiv`-related but not `Eq`. -/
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

/-- Named read-pointwise Setoid on `Page h`.  Not a global `@[instance]`. -/
def pageSetoid (h : Nat) : Setoid (Page h) where
  r     := Page.Equiv
  iseqv := ⟨Page.Equiv.refl, Page.Equiv.symm, Page.Equiv.trans⟩

/-! ## Quotient type -/

/-- Extensional quotient of `Page h` by read-pointwise equivalence. -/
def PageQ (h : Nat) : Type := Quotient (pageSetoid h)

/-! ## `Page.toPageVal` -/

/-- Denotational map from compressed page to byte function. -/
def Page.toPageVal {h : Nat} (p : Page h) : PageVal (2^h) := p.readFin

/-! ## Round-trip theorems -/

/-- `toPageVal ∘ toPage = id`: reading after encoding recovers the original function. -/
theorem toPageVal_toPage {h : Nat} (f : PageVal (2^h)) :
    Page.toPageVal (PageVal.toPage f) = f := by
  ext i
  simp only [Page.toPageVal, Page.readFin]
  exact toPage_read f i.val i.isLt

/-- Round-trip up to `Page.Equiv`. -/
theorem toPage_toPageVal_equiv {h : Nat} (p : Page h) :
    Page.Equiv p (PageVal.toPage (Page.toPageVal p)) :=
  fun i => by
    simp only [Page.toPageVal, Page.readFin]
    exact (congr_fun (toPageVal_toPage p.readFin) i).symm

/-! ## Update congruence -/

/-- `updateFin` respects `Page.Equiv`.  Well-definedness witness for `PageLike.set` on `PageQ`. -/
theorem updateFin_congr {h : Nat} {p q : Page h} (i : Fin (2^h)) (b : UInt8)
    (heq : Page.Equiv p q) : Page.Equiv (p.updateFin i b) (q.updateFin i b) := by
  intro j
  show (p.update i.val b).read j.val = (q.update i.val b).read j.val
  by_cases hne : i.val = j.val
  · -- same index: both sides read back b
    rw [← hne]
    exact (read_update_eq p i.val i.isLt b).trans (read_update_eq q i.val i.isLt b).symm
  · -- different index: write is invisible
    rw [read_update_ne _ i.val j.val i.isLt j.isLt hne,
        read_update_ne _ i.val j.val i.isLt j.isLt hne]
    exact heq j

/-! ## `PageQ h ≃ PageVal (2^h)` -/

/-- Checked `Equiv` between `PageQ h` and `PageVal (2^h)`.

Forward: lift `Page.toPageVal` over the quotient (well-defined by `funext`).
Backward: `Quotient.mk ∘ PageVal.toPage`.
No `sorry`, no `native_decide`. -/
def pageQEquivPageVal (h : Nat) : PageQ h ≃ PageVal (2^h) where
  toFun    := Quotient.lift Page.toPageVal (fun _ _ heq => funext heq)
  invFun f := Quotient.mk (pageSetoid h) (PageVal.toPage f)
  left_inv  := Quotient.ind (fun p =>
    Quotient.sound (Page.Equiv.symm (toPage_toPageVal_equiv p)))
  right_inv := toPageVal_toPage

end Silmaril.Proofs.Machine.Page
