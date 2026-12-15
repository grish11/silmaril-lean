module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Indexed
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Formats.Sqlite.Sqlar.Logical

private theorem collect_iff (get : Nat → Option Row) (n start : Nat) (xs : List Row) :
    Indexed.collect get start n = some xs ↔
      n = xs.length ∧ ∀ j < n, get (start + j) = xs[j]? := by
  induction n generalizing start xs with
  | zero => cases xs <;> simp [Indexed.collect]
  | succ n ih =>
    constructor
    · intro h
      simp [Indexed.collect, Option.bind_eq_some_iff] at h
      obtain ⟨r, hr, rest, hs, rfl⟩ := h
      obtain ⟨len, reads⟩ := (ih ..).mp hs
      refine ⟨by simp [len], ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hr
      | succ j => simpa [Nat.add_right_comm, Nat.add_assoc] using reads j (by omega)
    · rintro ⟨len, reads⟩
      cases xs with
      | nil => simp at len
      | cons r rs =>
        have hr : get start = some r := by simpa using reads 0 (by omega)
        have hs : Indexed.collect get (start + 1) n = some rs := by
          apply (ih ..).mpr
          refine ⟨by simpa using len, ?_⟩
          intro j hj
          simpa [Nat.add_right_comm, Nat.add_assoc] using reads (j + 1) (by omega)
        simp [Indexed.collect, hr, hs]

theorem indexed_complete (i : Indexed) (xs : List Row) :
    facts i (.complete xs) ↔ i.completeCount? = some xs.length ∧
      ∀ j < xs.length, i.member? j = xs[j]? := by
  simp [facts, Observer.completeArchive?, Option.bind_eq_some_iff, collect_iff]
  grind

theorem indexed_facts {i : Indexed} {o : Observations} (h : i.Adequate o) :
    (facts i).Equiv (facts o) := by
  have archive : Observer.completeArchive? i = some o.archive :=
    (indexed_complete ..).mpr ⟨h.count, h.members⟩
  intro f
  cases f with
  | complete xs => simp only [facts, archive]; rfl
  | present => simp [facts, Observer.present, h.present]
  | vacant => simp [facts, Observer.vacant, h.vacant]
  | reserved => simp [facts, Observer.reserved, h.reserved]

theorem snapshot_adequate (o : Observations) : (Indexed.ofSnapshot o).Adequate o := by
  constructor <;> simp [Indexed.ofSnapshot]

theorem archiveOnly_sub {α : Type} [Observer α] (o : α) :
    (facts (ArchiveOnly.mk o)).Subset (facts o) := by
  intro f
  cases f <;> simp [facts, Observer.completeArchive?, Observer.vacant, Observer.reserved,
    Observer.present]

theorem indexed_evalUsing {β : Type} [Backend β] (b : β) {i : Indexed} {o : Observations}
    (h : i.Adequate o) (l : Limits) (q : Request) :
    evalUsing b l q i = evalUsing b l q o := by
  have archive : Observer.completeArchive? i = Observer.completeArchive? o :=
    (indexed_complete ..).mpr ⟨h.count, h.members⟩
  have pre : preflight l q i = preflight l q o := by simp only [preflight, archive]
  have occ : occupiedRoot i = occupiedRoot o := by
    funext e
    simp [occupiedRoot, Observer.present, Observer.reserved, h.present, h.reserved]
  have act : perform q i = perform q o := by
    funext rows es
    simp [perform, occ, Observer.vacant, h.vacant]
  have post : finish q i = finish q o := by
    funext xs rows es
    simp only [finish, act]
  simp only [evalUsing, pre, post]

end Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
