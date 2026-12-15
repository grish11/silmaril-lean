module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Defs

namespace Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain

open Silmaril.Formats.Parquet MapPage.V2Plain

private theorem entries_exact (xs : List Entry) :
    entries (xs.map fun e => some e.1) (xs.map Prod.snd) = some xs := by
  induction xs with
  | nil => rfl
  | cons e _ ih => simp [entries, ih]

private theorem entries_sound {ks vs : List (Option Int32)} {xs : List Entry}
    (h : entries ks vs = some xs) :
    ks = xs.map (fun e => some e.1) ∧ vs = xs.map Prod.snd := by
  induction ks generalizing vs xs with
  | nil => cases vs <;> simp_all [entries]
  | cons k ks ih =>
    cases k with
    | none => simp [entries] at h
    | some k =>
      cases vs with
      | nil => simp [entries] at h
      | cons v vs =>
        cases tail : entries ks vs with
        | none => simp [entries, tail] at h
        | some ys =>
          simp only [entries, tail, Option.map_some, Option.some.injEq] at h
          subst xs
          obtain ⟨left, right⟩ := ih tail
          simp [left, right]

private theorem row_exact (row : Row) : pairRow (keys row) (values row) = some row := by
  cases row <;> simp [pairRow, keys, values, entries_exact]

private theorem row_sound {k v : ListPage.Row} {row : Row} (h : pairRow k v = some row) :
    k = keys row ∧ v = values row := by
  cases k <;> cases v <;> simp [pairRow] at h
  · subst row; exact ⟨rfl, rfl⟩
  · rename_i ks vs
    cases e : entries ks vs with
    | none => simp [e] at h
    | some xs =>
      simp [e] at h
      subst row
      obtain ⟨left, right⟩ := entries_sound e
      simp [keys, values, left, right]

public theorem align_iff {ks vs : List ListPage.Row} {out : List Row} :
    align ks vs = some out ↔ ks = out.map keys ∧ vs = out.map values := by
  constructor
  · intro h
    induction ks generalizing vs out with
    | nil => cases vs <;> simp_all [align]
    | cons k ks ih =>
      cases vs with
      | nil => simp [align] at h
      | cons v vs =>
        cases head : pairRow k v with
        | none => simp [align, head] at h
        | some x =>
          cases tail : align ks vs with
          | none => simp [align, head, tail] at h
          | some xs =>
            simp [align, head, tail] at h
            subst out
            obtain ⟨l, r⟩ := row_sound head
            obtain ⟨ls, rs⟩ := ih tail
            simp [l, r, ls, rs]
  · rintro ⟨rfl, rfl⟩
    induction out with
    | nil => rfl
    | cons x xs ih => simp [align, row_exact, ih]

private theorem entries_exist (ks vs : List (Option Int32)) (required : none ∉ ks)
    (len : ks.length = vs.length) : ∃ xs, entries ks vs = some xs := by
  induction ks generalizing vs with
  | nil => cases vs <;> simp_all [entries]
  | cons k ks ih =>
    cases k with
    | none => simp at required
    | some k =>
      cases vs with
      | nil => simp at len
      | cons v vs =>
        obtain ⟨xs, h⟩ := ih vs (by simpa using required) (by simpa using len)
        exact ⟨(k, v) :: xs, by simp [entries, h]⟩

private theorem row_exists (k v : ListPage.Row) (required : none ∉ k.getD [])
    (same : shape k = shape v) : ∃ x, pairRow k v = some x := by
  cases k <;> cases v <;> simp [shape] at same
  · exact ⟨none, rfl⟩
  · rename_i ks vs
    obtain ⟨xs, h⟩ := entries_exist ks vs required same
    exact ⟨some xs, by simp [pairRow, h]⟩

public theorem align_exists (ks vs : List ListPage.Row) (required : ∀ row ∈ ks, none ∉ row.getD []) :
    (∃ out, align ks vs = some out) ↔ ks.map shape = vs.map shape := by
  constructor
  · rintro ⟨out, joined⟩
    obtain ⟨rfl, rfl⟩ := align_iff.mp joined
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro row _
    cases row <;> simp [shape, keys, values]
  · intro same
    induction ks generalizing vs with
    | nil => cases vs <;> simp_all [align]
    | cons k ks ih =>
      cases vs with
      | nil => simp at same
      | cons v vs =>
        obtain ⟨one, tail⟩ := List.cons.inj same
        obtain ⟨x, h⟩ := row_exists k v (required k (by simp)) one
        obtain ⟨xs, t⟩ := ih vs (fun _ mem => required _ (List.mem_cons_of_mem _ mem)) tail
        exact ⟨x :: xs, by simp [align, h, t]⟩

private def step (k : Int32) (old : Option (Option Int32)) (e : Entry) :=
  if e.1 = k then some e.2 else old

private theorem skip (k : Int32) (xs : List Entry) (absent : ∀ e ∈ xs, e.1 ≠ k)
    (seed : Option (Option Int32)) : xs.foldl (step k) seed = seed := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, step, ite_eq_right (absent x (by simp))]
    exact ih (fun e h => absent e (List.mem_cons_of_mem _ h))

public theorem last_wins (k : Int32) (v : Option Int32) (before after : List Entry)
    (last : ∀ e ∈ after, e.1 ≠ k) :
    lookup k (before ++ (k, v) :: after) = some v := by
  change (before ++ (k, v) :: after).foldl (step k) none = _
  rw [List.foldl_append, List.foldl_cons, skip k after last]
  simp [step]

public theorem missing_iff (k : Int32) (xs : List Entry) :
    lookup k xs = none ↔ ∀ e ∈ xs, e.1 ≠ k := by
  have aux (seed : Option (Option Int32)) :
      xs.foldl (step k) seed = none ↔ seed = none ∧ ∀ e ∈ xs, e.1 ≠ k := by
    induction xs generalizing seed with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      by_cases hits : x.1 = k <;> simp [step, hits]
  change xs.foldl (step k) none = none ↔ _
  simpa only [true_and] using aux none

end Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain
