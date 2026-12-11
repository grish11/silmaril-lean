module

public import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryDeclaration

open Silmaril.Formats.Sqlite.Schema
open Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration
open Silmaril.SQLite.Relational.Resolved

variable {fmt : Nat} {owner : String} {cols : InlinePrimary.Columns} {c : Clause cols.length}
  (r : Resolution fmt owner cols c) (L : Language)

theorem selected : resolve fmt owner cols c = .ok r := by
  unfold resolve
  rw [dite_eq_right (not_not.mpr r.modern), dite_eq_right (not_not.mpr r.ordinary),
    dite_eq_right (not_not.mpr ⟨r.plain, r.names⟩)]
  split
  · rename_i h; simp [r.resolved] at h
  · rename_i key h
    have : key = r.key := Option.some.inj (h.symm.trans r.resolved)
    subst key
    rw [dite_eq_left r.binary, dite_eq_left r.distinct]
    rfl

include r in
private theorem binds_term (x : Ordered String) (y : Ordered (Fin cols.length))
    (h : term? cols x = some y) : Binds cols x y := by
  simp only [term?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, hy⟩ := h
  cases Option.some.inj hy
  have found := List.find?_some hi
  have he : nameKey (cols.get i).name = nameKey x.value := beq_iff_eq.mp found
  exact ⟨fun j => ⟨fun hj => r.names (hj.trans he.symm), fun hj => hj ▸ he⟩, rfl, rfl⟩

theorem terms : List.Forall₂ (Binds cols) (c.terms cols).columns r.key.columns := by
  have h := r.resolved
  cases c with
  | onColumn p =>
    have eq : p.key = r.key := Option.some.inj h
    rw [← eq]
    exact .cons ⟨fun i => r.names.eq_iff, rfl, rfl⟩ .nil
  | onTable kind xs =>
    simp only [Clause.key?, bind, Option.bind_eq_some_iff] at h
    obtain ⟨first, hf, rest, hr, he⟩ := h
    rw [← Option.some.inj he]
    exact .cons (binds_term r _ _ hf)
      (List.Forall₂.imp (binds_term r) (List.mapM_eq_some_iff_forall₂.mp hr))

private theorem exception (deny : c.allowsAlias ≠ true) : r.key.first.direction = .desc := by
  cases c with
  | onTable _ _ => exact (deny rfl).elim
  | onColumn p =>
    have eq : p.key = r.key := Option.some.inj r.resolved
    rw [← eq]
    cases h : p.direction
    · simp [Clause.allowsAlias, h] at deny
    · exact h

theorem wf : (r.table L).WF where
  names := r.names
  types := fun i => by
    change TypeValid (cols.get i).type
    cases (cols.get i).type
    trivial
  supplied := ⟨r.key.first.value, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied _⟩
  layout := by
    change Layout.Valid (r.table L) r.layout
    unfold Resolution.layout
    split
    · exact .clustered _ (fun _ _ => rfl)
    · split
      · rename_i h
        exact .alias _ _ rfl h.2.1
      · rename_i h
        exact .indexed _ (fun _ _ => rfl) (fun single int => exception r (fun a => h ⟨single, int, a⟩))

theorem inline_table {row} (e : InlinePrimary.Elaboration fmt row cols) :
    (ofInline e).table L = e.table L := by
  have same : (ofInline e).layout = e.primary.layout cols := by
    cases ht : e.primary.tree <;> simp [ht, Resolution.layout, Clause.tree, Resolution.AliasEligible, Clause.allowsAlias,
      ofInline, InlinePrimary.Inline.key, InlinePrimary.Inline.layout]
  simp only [Resolution.table, InlinePrimary.Elaboration.table, same]

open Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Source

theorem capture_chars (xs : List Atom) (input : List Char) :
    (capture xs input).chars = input := by
  induction xs generalizing input with
  | nil => rfl
  | cons _ _ ih =>
    simp only [capture, Trace.chars, ih, List.take_append_drop,
      List.takeWhile_append_dropWhile]

theorem covers {tr : Trace} {prev : Bool} {xs : List Atom} (h : tr.fits prev xs = true) :
    Covers prev xs tr.chars := by
  induction tr generalizing prev xs with
  | endOfInput tail =>
    cases xs with
    | nil => exact .done h
    | cons => cases h
  | step gap raw rest ih =>
    cases xs with
    | nil => cases h
    | cons a more =>
      simp only [Trace.fits, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hg, ha⟩, sep⟩, hs⟩ := h
      refine .step hg ha ?_ (ih hs)
      intro hp hw hr he
      simp [hp, hw, he, hr] at sep

theorem table_selected {row tree terms} (e : TableCheck fmt row cols tree terms) :
    checkTable fmt row cols tree terms = .ok e := by
  unfold checkTable
  rw [dite_eq_left e.owner]
  dsimp only
  obtain ⟨_, tr, cap, ok, r⟩ := e
  subst tr
  rw [dite_eq_left ok, selected r]

end Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryDeclaration
