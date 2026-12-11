module

public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Defs
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire.Roles

theorem pointer_iff {i : File.Image} {n : Nat} {e : File.PointerEntry} :
    File.pointerEntry? i n = some e ↔ PointerAt i n e := by
  constructor
  · intro h
    unfold File.pointerEntry? at h
    split at h
    · contradiction
    next domain =>
      simp at domain
      obtain ⟨⟨⟨auto, lo⟩, hi⟩, unlocked⟩ := domain
      simp only at h
      split at h
      · contradiction
      next after =>
        simp only [bind, Option.bind_eq_some_iff] at h
        obtain ⟨v, hv, tag, ht, kind, hk, parent, hp, h⟩ := h
        split at h
        · contradiction
        next bound =>
          have result : e = ⟨kind, parent⟩ ∧ ParentOk e := by
            cases kind <;> by_cases hz : parent = 0 <;> simp [hz] at h <;>
              subst e <;> simp [ParentOk, hz]
          obtain ⟨rfl, ok⟩ := result
          exact ⟨auto, lo, hi, unlocked, by omega,
            ⟨v, hv, Option.bind_eq_some_iff.mpr ⟨tag, ht, hk⟩, hp⟩, Nat.le_of_not_gt bound, ok⟩
  · rintro ⟨auto, lo, hi, unlocked, after, ⟨v, hv, tag, parent⟩, bound, ok⟩
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp tag
    unfold slot at hb parent
    unfold File.pointerEntry?
    simp [auto, Nat.not_lt.mpr lo, Nat.not_lt.mpr hi, unlocked, Nat.not_le.mpr after,
      hv, hb, hk, parent, Nat.not_lt.mpr bound]
    obtain ⟨kind, p⟩ := e
    cases kind <;> simp_all [ParentOk]

theorem slot_bounded (h : File.Header) (n : Nat) (lo : 3 ≤ n)
    (after : File.pointerMapPage h n < n) : slot h n + 5 ≤ h.usableSize := by
  let s := h.usableSize / 5 + 1
  have hm := Nat.mod_lt (n - 2) (show 0 < s by omega)
  have hd := Nat.mod_add_div (n - 2) s
  rw [Nat.mul_comm s] at hd
  unfold slot File.pointerMapPage at *
  simp only [show ¬ n < 2 by omega, ↓reduceIte] at *
  unfold s at hm hd
  split at after <;> rename_i cond <;> simp only [cond, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Even the displaced map remains in the same stride. -/
theorem map_fixed (h : File.Header) (n : Nat) (lo : 2 ≤ n) (usable : 480 ≤ h.usableSize) :
    2 ≤ File.pointerMapPage h n ∧
      File.pointerMapPage h (File.pointerMapPage h n) = File.pointerMapPage h n := by
  let s := h.usableSize / 5 + 1
  let k := (n - 2) / s
  let m := File.pointerMapPage h n
  have bounds : k * s + 2 ≤ m ∧ m ≤ k * s + 3 := by
    unfold m File.pointerMapPage
    simp only [show ¬ n < 2 by omega, ↓reduceIte]
    unfold k s
    split <;> omega
  have hs : 1 < s := by unfold s; omega
  have div : (m - 2) / s = k := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨by change 2 ≤ m; omega, ?_⟩
  change File.pointerMapPage h m = File.pointerMapPage h n
  unfold File.pointerMapPage
  simp only [show ¬ m < 2 by omega, show ¬ n < 2 by omega, ↓reduceIte]
  unfold k s at div
  rw [div]

theorem map_role {i : File.Image} {n : Nat} {e : File.PointerEntry} (a : PointerAt i n e)
    (usable : 480 ≤ i.header.usableSize) (cs : Integrity.Ownership.Claims) :
    RoleAt (.ofImage i) cs (File.pointerMapPage i.header n) .pointerMap := by
  let f := Integrity.Ownership.Frame.ofImage i
  let m := File.pointerMapPage i.header n
  obtain ⟨lo, fixed⟩ := map_fixed i.header n (by have := a.lower; omega) usable
  have map : f.pointerMap m = true := by
    change i.header.isPointerMapPage (File.pointerMapPage i.header n) = true
    simp [File.Header.isPointerMapPage, a.auto, lo, fixed]
  have unlocked : m ≠ f.lockPage := by
    intro eq
    rw [eq, Integrity.Ownership.lockPage_not_pointerMap] at map
    contradiction
  change RoleAt f cs m .pointerMap
  simp only [RoleAt, ite_eq_right unlocked, ite_eq_left map, and_true]
  exact ⟨Nat.le_trans (by decide) lo, Nat.le_trans a.afterMap.le a.upper⟩

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles
