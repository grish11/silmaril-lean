module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Shape
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Loops
import Std.Data.HashSet.Lemmas

/-! Discharge the type-name, signature, descriptor and GC checks on the located rows. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

open Lower.Check

private theorem params (f : FuncType) (h : ∀ p ∈ f.params, p.desc.1 = none) :
    checkUniqueParams f = .ok () := by
  simp only [checkUniqueParams]
  rw [skip]
  · rfl
  · intro x hx s
    rw [h x hx]

private abbrev Seen := Std.HashSet String

private def Free (seen : Seen) (ns : List String) : Prop :=
  ns.Nodup ∧ ∀ s ∈ ns, seen.contains s = false ∧ reservedTypeNames.contains s = false

private theorem next {s : String} {ns : List String} {seen : Seen}
    (h : Free seen (s :: ns)) : Free (seen.insert s) ns := by
  obtain ⟨hd, hf⟩ := h
  rw [List.nodup_cons] at hd
  refine ⟨hd.2, fun t ht => ?_⟩
  have ne : s ≠ t := fun e => hd.1 (e ▸ ht)
  simpa [ne] using hf t (by simp [ht])

private theorem insertions (r : RecType) (seen : Seen) (ns : List String)
    (f : Binding → Seen → Except String (ForInStep Seen))
    (hf : ∀ x a, a.contains (key x) = false → reservedTypeNames.contains (key x) = false →
      f x a = .ok (.yield (a.insert (key x))))
    (h : Free seen (keys r ++ ns)) :
    ∃ out, forIn r seen f = .ok out ∧ Free out ns := by
  induction r generalizing seen with
  | nil => exact ⟨seen, rfl, h⟩
  | cons x r ih =>
    obtain ⟨a, b⟩ := h.2 (key x) (by simp [keys])
    obtain ⟨o, ho, hh⟩ := ih _ (next h)
    exact ⟨o, by simp [List.forIn_cons, hf x seen a b, okBind, ho], hh⟩

private theorem seenGroups (gs : List RecType) (seen : Seen)
    (f : RecType → Seen → Except String (ForInStep Seen))
    (hf : ∀ r ∈ gs, ∀ a ns, Free a (keys r ++ ns) →
      ∃ out, f r a = .ok (.yield out) ∧ Free out ns)
    (h : Free seen (gs.flatMap keys)) :
    ∃ out, forIn gs seen f = .ok out := by
  induction gs generalizing seen with
  | nil => exact ⟨_, rfl⟩
  | cons r gs ih =>
    obtain ⟨o, ho, hh⟩ := hf r (by simp) seen (gs.flatMap keys) h
    rw [List.forIn_cons, ho, okBind]
    exact ih o (fun x hx => hf x (by simp [hx])) hh

private theorem names (xs : List Row)
    (hc : ∀ x ∈ xs, ∀ b ∈ x.1, Clean b.desc.2)
    (hf : Free {} ((xs.map Prod.fst).flatMap keys)) :
    checkTypeNames (xs.map row) = .ok () := by
  unfold checkTypeNames
  have ht : xs.filterMap (fun x => some x.1) = xs.map Prod.fst := by simp
  simp only [List.filterMap_map, Function.comp_def, row, ht]
  rw [skip (xs.map row)]
  · simp only [pure_bind]
    generalize he : forIn (m := Except String) (xs.map Prod.fst) ({} : Seen) _ = result
    obtain ⟨out, ho⟩ : ∃ out, result = .ok out := by
      rw [← he]
      apply seenGroups _ _ _ ?_ hf
      intro r hr seen ns hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      generalize hi : forIn (m := Except String) x.1 seen _ = run
      obtain ⟨a, ha, hh⟩ : ∃ a, run = .ok a ∧ Free a ns := by
        rw [← hi]
        apply insertions _ _ _ _ ?_ hs
        intro y z hy hz
        unfold key at hy hz
        simp only [hy, hz, key, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨a, ?_, hh⟩
      rw [ha, okBind, skip]
      · rfl
      · intro y hy z
        have hy' := (hc x hx y hy).2.2.2
        cases ht : y.desc.2.typ <;> try rfl
        rw [ht] at hy'
        simp only [params _ hy'.1]
        rfl
    rw [ho]; rfl
  · rintro _ hy a
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    rfl

private theorem stays {α β : Type} (xs : List α) (z : β) (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ xs, f x z = pure (.yield z)) : forIn xs z f = pure z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, h x (by simp), pure_bind]
    exact ih (fun y hy => h y (by simp [hy]))

private theorem defs (T : Elab.GC.TypeTable) (hc : ∀ d ∈ T, Clean d.sub) :
    T.checkDefs = none := by
  simp only [Elab.GC.TypeTable.checkDefs]
  rw [stays]
  · simp only [pure_bind]
    rw [stays]
    · rfl
    · intro d hd
      obtain ⟨hs, _, _, ht⟩ := hc d hd
      cases he : d.sub.typ <;> simp [he, hs] at *
  · intro di hi
    obtain ⟨hs, hd, he, _⟩ := hc _ (List.fst_mem_of_mem_zipIdx hi)
    simp [hs, hd, he]

private theorem table (xs : List Row) (hc : ∀ x ∈ xs, ∀ b ∈ x.1, Clean b.desc.2) :
    (Elab.GC.TypeTable.ofRecTypes (xs.map Prod.fst)).checkDefs = none := by
  apply defs
  intro d hd
  unfold Elab.GC.TypeTable.ofRecTypes at hd
  obtain ⟨_, hgs, hd⟩ := List.mem_flatten.mp hd
  obtain ⟨⟨g, i⟩, hg, rfl⟩ := List.mem_map.mp hgs
  obtain ⟨⟨b, j⟩, hb, rfl⟩ := List.mem_map.mp hd
  obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hg)
  exact hc x hx b (he.symm ▸ List.fst_mem_of_mem_zipIdx hb)

public theorem checked {xs : List Row} {pre post : List Signature} (hn : xs.map norm = groups pre post) :
    checkModule (xs.map row) = .ok () := by
  have hc := clean_rows hn
  have hf : Free {} ((xs.map Prod.fst).flatMap keys) := by
    rw [all_keys hn]
    refine ⟨unique_keys _, ?_⟩
    intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨by simp, unreserved i⟩
  have ht : xs.filterMap (fun x => some x.1) = xs.map Prod.fst := by simp
  simp only [checkModule, names xs hc hf, okBind, declaredSigs, List.flatMap_map, Function.comp_def,
    row, emptyMap, List.forIn_nil, pure_bind, List.filterMap_map, ht, table xs hc]
  rw [skip]
  · with_unfolding_all rfl
  · rintro _ hy a
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    simp only [row]
    rw [skip]
    · rfl
    · intro y hy b
      have h := (hf.2 (key y) (List.mem_flatMap.mpr
        ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)).2
      unfold key at h
      have ht := (hc x hx y hy).2.2.2
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases he : y.desc.2.typ <;> first | rfl | simp [he] at ht

public theorem descriptors (xs : List Row) (hc : ∀ x ∈ xs, ∀ b ∈ x.1, Clean b.desc.2) :
    usesCustomDescriptors (xs.map row) = false := by
  simp only [usesCustomDescriptors, List.any_map, Function.comp_def, row, List.any_eq_false, ← Bool.eq_false_iff]
  intro x hx y hy
  obtain ⟨_, hd, he, ht⟩ := hc x hx y hy
  rw [hd, he]
  cases h : y.desc.2.typ <;> simp only [h] at ht
  · exact ht.2
  · exact ht.2

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
