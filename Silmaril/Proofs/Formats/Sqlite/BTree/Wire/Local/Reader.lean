module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire
open Silmaril.Formats.Sqlite.BTree.Wire.Local

variable {f : Integrity.Ownership.Frame} {bytes : File.View} {u n : Nat} {v : PageView}

theorem unchecked_iff :
    readPageUnchecked? bytes u n = some v ↔ Framed bytes u n v := by
  constructor
  · intro h
    unfold readPageUnchecked? at h
    split at h
    next fits =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨b, hb, k, hk, first, hf, count, hc, content, hd, frag, hg, h⟩ := h
      cases k <;> simp only [PageKind.isInterior, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      all_goals
        obtain ⟨right, hr, ptrs, hp, cells, hs, tail, ht, logical, hl, rfl⟩ := h
        refine ⟨fits, rfl, rfl, rfl, Option.bind_eq_some_iff.mpr ⟨b, hb, hk⟩,
          hf, hc, hd, hg, ?_, rfl, hp, hs, ht, hl⟩
        first | exact hr | exact congrArg some hr
    next => contradiction
  · intro h
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp h.tag
    simp only [readPageUnchecked?, ite_eq_left h.fits, bind, Option.bind_eq_some_iff, pure]
    refine ⟨b, hb, _, hk, _, h.first, _, h.count, _, h.content, _, h.fragments, ?_⟩
    obtain ⟨num, size, page, ⟨k, first, count, content, frag, right⟩, span, ptrs, cells, tail, logical⟩ := v
    cases k <;> simp only [PageKind.isInterior, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_some_iff, Option.some.injEq]
    all_goals
      refine ⟨right, ?_, _, h.pointers, _, h.cells, _, h.tail, _, h.logical, ?_⟩
      · first | exact h.right | exact Option.some.inj h.right
      · simp only [PageView.mk.injEq, and_true, true_and]
        exact ⟨h.number.symm, h.usable.symm, h.source.symm, h.array.symm⟩

theorem wire_iff :
    readPage? bytes u n = some v ↔ Framed bytes u n v ∧ v.coherentOk = true := by
  rw [← unchecked_iff]
  unfold readPage?
  cases readPageUnchecked? bytes u n with
  | none => simp
  | some w =>
    by_cases hc : w.coherentOk = true <;> simp [hc] <;> grind

theorem read_iff {p : Page f n} :
    read? f n bytes = some p ↔ readPage? bytes f.header.usableSize n = some p.view := by
  rw [read?, Option.pbind_eq_some_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    split at h
    · obtain ⟨bs, hb, eq⟩ := Option.pbind_eq_some_iff.mp h
      cases Option.some.inj eq
      exact hw
    · contradiction
  · intro h
    refine ⟨p.view, h, ?_⟩
    rw [dite_eq_left p.layout, Option.pbind_eq_some_iff]
    exact ⟨p.freeblocks, p.scanned, rfl⟩

theorem projected_iff :
    (read? f n bytes).map Page.view = some v ↔ Reads f n bytes v := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨raw, ok⟩ := wire_iff.mp (read_iff.mp hp)
    exact ⟨raw, ok, p.layout, _, p.scanned⟩
  · rintro ⟨raw, ok, layout, blocks, scanned⟩
    have hw := wire_iff.mpr ⟨raw, ok⟩
    let p : Page f n := ⟨v, blocks, ⟨bytes, hw⟩, layout, scanned⟩
    exact ⟨p, read_iff.mpr hw, rfl⟩

theorem page_reads (p : Page f n) : Reads f n p.view.page p.view := by
  obtain ⟨source, hw⟩ := p.origin
  obtain ⟨raw, ok⟩ := wire_iff.mp hw
  rw [raw.source]
  exact ⟨raw, ok, p.layout, _, p.scanned⟩

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local
