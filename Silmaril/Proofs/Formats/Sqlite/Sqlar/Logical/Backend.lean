module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Formats.Sqlite.Sqlar.Logical

private theorem inflateRef_some (p : Packed) (raw : ByteArray) :
    inflateRef p = some raw ↔ Inflates p raw := by
  have shorter := p.shorter
  unfold inflateRef Inflates fileData
  split <;> grind

theorem inflateRef_iff (p : Packed) (a : Option ByteArray) :
    inflateRef p = a ↔ Verdict p a := by
  cases a with
  | some raw => exact inflateRef_some p raw
  | none =>
    simp only [Verdict, ← inflateRef_some]
    cases inflateRef p <;> simp

theorem reference_correct (l : Limits) : Backend.Correct Reference.leanZlib l where
  sound p a h := (inflateRef_iff p a).mp (Except.ok.inj h)
  complete p _ := ⟨inflateRef p, rfl⟩

variable {α β : Type} [Observer α] [Backend β]

theorem capped_sound {b : β} (h : Backend.Sound b) (k : Nat) : Backend.Sound (Capped.mk b k) := by
  intro p a ok
  change (if p.stored.size ≤ k then Backend.inflate b p else .error .limit) = .ok a at ok
  split at ok
  · exact h p a ok
  · cases ok

theorem capped_correct {b : β} {l : Limits} (h : Backend.Correct b l) (k : Nat)
    (cap : ∀ n, Fits l .packedBytes n → n ≤ k) : Backend.Correct (Capped.mk b k) l where
  sound := capped_sound h.sound k
  complete p fits := by
    change ∃ a, (if p.stored.size ≤ k then Backend.inflate b p else .error .limit) = .ok a
    rw [ite_eq_left (cap _ fits)]
    exact h.complete _ fits

private theorem packed_ref {r : Row} {p : Packed} (h : packed? r = some p) :
    (inflateRef p).map Content.file = decode r.sz r.data := by
  cases hd : r.data <;> simp [packed?, hd] at h
  obtain ⟨shorter, rfl⟩ := h
  simp only [inflateRef, decode]
  split <;> grind

private theorem packed_fits {l : Limits} {q : Request} {r : Row} {p : Packed}
    (h : packed? r = some p) (fits : PayloadFits l q r) : Fits l .packedBytes p.stored.size := by
  cases hd : r.data <;> simp [packed?, hd] at h
  obtain ⟨shorter, rfl⟩ := h
  simpa [PayloadFits, hd, shorter] using fits

private theorem decode_refines {b : β} (sound : Backend.Sound b) (r : Row) :
    decodeUsing b r = .ok (decode r.sz r.data) ∨
      ∃ why p, decodeUsing b r = .error why ∧ packed? r = some p ∧
        Backend.inflate b p = .error why := by
  cases h : packed? r with
  | none => exact .inl (by simp [decodeUsing, h])
  | some p =>
    cases hi : Backend.inflate b p with
    | error why => exact .inr ⟨why, p, by simp [Except.map, decodeUsing, h, hi], rfl, hi⟩
    | ok a =>
      have ha := (inflateRef_iff p a).mpr (sound p a hi)
      exact .inl (by simp [Except.map, decodeUsing, h, hi, ← ha, packed_ref h])

private theorem read_refines {b : β} (sound : Backend.Sound b) (xs : List Row) :
    readUsing b xs = .ok (readRows xs) ∨
      ∃ why r p, readUsing b xs = .error why ∧ r ∈ xs ∧ packed? r = some p ∧
        Backend.inflate b p = .error why := by
  induction xs with
  | nil => exact .inl rfl
  | cons r rs ih =>
    cases hs : shape r
    · exact .inl (by simp [readUsing, readRows, hs, guard]; rfl)
    rcases decode_refines sound r with hd | ⟨why, p, hd, packed, refused⟩
    · cases hc : decode r.sz r.data with
      | none => exact .inl (by simp [readUsing, readRows, hs, guard, hd, hc]; rfl)
      | some c =>
        rcases ih with ht | ⟨why, s, p, ht, mem, packed, refused⟩
        · left
          cases hr : readRows rs <;> simp [readUsing, readRows, hs, guard, hd, hc, ht, hr] <;> rfl
        · exact .inr ⟨why, s, p, by simp [readUsing, hs, hd, hc, ht]; rfl, by simp [mem], packed, refused⟩
    · exact .inr ⟨why, r, p, by simp [readUsing, hs, hd]; rfl, by simp, packed, refused⟩

theorem evalUsing_refines {b : β} (sound : Backend.Sound b) (l : Limits) (q : Request) (o : α) :
    evalUsing b l q o = .ok (evalWith l q o) ∨
      ∃ why xs r p, evalUsing b l q o = .error why ∧ preflight l q o = .ok xs ∧
        r ∈ xs ∧ packed? r = some p ∧ Backend.inflate b p = .error why := by
  cases hx : preflight l q o with
  | error => exact .inl (by simp [evalUsing, evalWith, hx])
  | ok xs =>
    rcases read_refines sound (xs.mergeSort byName) with h | ⟨why, r, p, h, mem, packed, refused⟩
    · exact .inl (by simp [Except.map, evalUsing, evalWith, hx, h])
    · exact .inr ⟨why, xs, r, p, by simp [Except.map, evalUsing, hx, h], rfl, by simpa using mem, packed, refused⟩

theorem evalUsing_agrees {b : β} (sound : Backend.Sound b) {l : Limits}
    {q : Request} {o : α} {out : Result} (done : evalUsing b l q o = .ok out) :
    evalWith l q o = out := by
  rcases evalUsing_refines sound l q o with same | ⟨_, _, _, _, refused, _⟩
  · exact Except.ok.inj (same.symm.trans done)
  · rw [done] at refused
    cases refused

theorem evalUsing_of_handles {b : β} (sound : Backend.Sound b) (l : Limits)
    (q : Request) (o : α) (cover : ∀ xs, preflight l q o = .ok xs → Backend.Handles b xs) :
    evalUsing b l q o = .ok (evalWith l q o) := by
  rcases evalUsing_refines sound l q o with same | ⟨_, xs, r, p, _, hx, mem, packed, refused⟩
  · exact same
  · obtain ⟨_, done⟩ := cover xs hx r mem p packed
    rw [done] at refused
    cases refused

theorem evalUsing_correct {b : β} {l : Limits} (h : Backend.Correct b l)
    (q : Request) (o : α) : evalUsing b l q o = .ok (evalWith l q o) := by
  apply evalUsing_of_handles h.sound
  intro xs admitted r mem p packed
  have bounds : WithinRows l q xs := by
    grind [preflight]
  exact h.complete _ (packed_fits packed (bounds.2.2.2 r mem).2)

end Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
