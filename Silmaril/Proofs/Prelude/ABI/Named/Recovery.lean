module

public import Silmaril.Prelude.ABI.Named.Defs

public section

namespace Silmaril.Proofs.Prelude.ABI.Named

open Silmaril.ABI Silmaril.OffsetSet

variable {α : Type*}

private theorem fieldRow_injective : Function.Injective (@fieldRow α) := by
  rintro ⟨a, i, s, n, hn⟩ ⟨b, j, t, m, hm⟩ h
  simp only [fieldRow, Placement.Row.indexAlign, Prod.mk.injEq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

private theorem index_eq (p : Plan α) {i : Nat} {x : α × Placement.Row}
    (h : p.rows[i]? = some x) : x.2.index = i := by
  have e : (p.rows.map Prod.snd).map Placement.Row.index = List.range p.fields.length := by simp
  have k := congrArg (fun xs : List Nat => xs[i]?) e
  rw [List.getElem?_map, List.getElem?_map, h] at k
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp k.symm
  simpa using hv.symm

theorem lookup (p : Plan α) (i : Nat) (x : α × Placement.Row) :
    p.rows[i]? = some x ↔ x.2.index = i ∧ fieldRow x ∈ Named.listRows p.fieldRows := by
  constructor
  · intro h
    exact ⟨index_eq p h, List.mem_map.mpr ⟨x, List.mem_of_getElem? h, rfl⟩⟩
  · rintro ⟨hi, hm⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    rw [fieldRow_injective he] at hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
    rwa [← hi, index_eq p hj]

variable {δ : Type*}

theorem mem_field (ps : List (Piece α)) (pad : Span → δ) (l : FieldLabel α) (s : Span) :
    (Sum.inl l, s) ∈ ps.map (Piece.toRow pad) ↔
      (l, s) ∈ (ps.filterMap Sum.getLeft?).map fieldRow := by
  induction ps with
  | nil => simp
  | cons e es ih =>
    cases e <;>
      simp [List.filterMap_cons, Piece.toRow, Piece.span, Piece.erase, Placement.Piece.span,
        Sum.getLeft?, fieldRow, ih]

theorem mem_padding (ps : List (Piece α)) (pad : Span → δ) (d : δ) (s : Span) :
    (Sum.inr d, s) ∈ ps.map (Piece.toRow pad) ↔
      (d, s) ∈ (ps.filterMap Sum.getRight?).map (fun t => (pad t, t)) := by
  induction ps with
  | nil => simp
  | cons e es ih =>
    cases e <;>
      simp [List.filterMap_cons, Piece.toRow, Piece.span, Piece.erase, Placement.Piece.span,
        Sum.getRight?, ih]

end Silmaril.Proofs.Prelude.ABI.Named
