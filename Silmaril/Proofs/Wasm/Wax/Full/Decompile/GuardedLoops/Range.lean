module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Core

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

namespace Slots

open GuardedLoops.Slots

theorem nextValid (c : Cursor) (h : c.Valid) (a : Op) :
    (advance c a).Valid ∧ c.count ≤ (advance c a).count := by
  cases a <;> simp_all [advance, Cursor.Valid, Cursor.next]; omega

theorem initial : start.Valid := ⟨by decide, by decide⟩

end Slots

open GuardedLoops.Slots (Cursor advance leave)

theorem kept {c u : Cursor} (h : c.Valid) (le : c.count ≤ u.count) : (leave c u).Valid := by
  simp only [Cursor.Valid, Cursor.next, leave] at *; omega

theorem validEnd {c : Cursor} (h : c.Valid) (p : Plan) :
    (finish c p).Valid ∧ c.count ≤ (finish c p).count := by
  induction p generalizing c with
  | exit => exact ⟨h, Nat.le_refl _⟩
  | op a p ih =>
    obtain ⟨v, l⟩ := Slots.nextValid c h a
    obtain ⟨w, m⟩ := ih v
    exact ⟨w, Nat.le_trans l m⟩
  | child q p iq ip =>
    obtain ⟨_, l⟩ := iq h
    obtain ⟨v, m⟩ := ip (kept h l)
    exact ⟨v, Nat.le_trans l m⟩

open GuardedLoops.Slots (Cursor advance leave start edge)

structure Within (r : Nat) (c : Cursor) (p : Plan) : Prop where
  valid : c.Valid
  fits : (finish c p).count ≤ r

theorem Within.active {r c p} (h : Within r c p) : c.active < 2 + r := by
  have := (validEnd h.valid p).2
  have := h.valid.1
  have := h.fits
  unfold Cursor.next at *
  omega

theorem Within.op {r c a p} (h : Within r c (.op a p)) : Within r (advance c a) p :=
  ⟨(Slots.nextValid c h.valid a).1, h.fits⟩

theorem Within.pair {r c a p} (h : Within r c (.op a p)) :
    (edge c a).1 < 2 + r ∧ (edge c a).2 < 2 + r := by
  have := h.active
  have := h.op.active
  cases a <;> simp only [edge, advance] at * <;> omega

theorem Within.rest {r c q p} (h : Within r c (.child q p)) : Within r (leave c (finish c q)) p :=
  ⟨kept h.valid (validEnd h.valid q).2, h.fits⟩

theorem Within.inner {r c q p} (h : Within r c (.child q p)) : Within r c q :=
  ⟨h.valid, Nat.le_trans (validEnd h.rest.valid p).2 h.fits⟩

theorem whole (p : Plan) : Within (count p) start p := ⟨Slots.initial, Nat.le_refl _⟩

theorem size (c : Cursor) (p : Plan) : (finish c p).count = c.count + bindings p := by
  induction p generalizing c with
  | exit => rfl
  | op a p ih => cases a <;> simp [finish, bindings, ih, advance]; omega
  | child q p iq ip => simp [finish, bindings, iq, ip, leave, Nat.add_assoc]

theorem destinations (c : Cursor) (p : Plan) : GuardedLoops.slots c p = List.range' c.next (bindings p) := by
  induction p generalizing c with
  | exit => rfl
  | op a p ih => cases a <;> simp [GuardedLoops.slots, bindings, ih, advance, Cursor.next, List.range'_succ, Nat.add_assoc]
  | child q p iq ip => simp [GuardedLoops.slots, iq, ip, leave, Cursor.next, size, bindings, ← Nat.add_assoc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
