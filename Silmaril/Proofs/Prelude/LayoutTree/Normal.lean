module

public import Silmaril.Prelude.LayoutTree.Normal.Defs

public section
namespace Silmaril.Proofs.Prelude.LayoutTree
open Silmaril.LayoutTree
variable {α : Type}

theorem sound {g : General α} (c : Choice g) : g.Derives c.term.flatten := by
  induction c with
  | leaf => rfl
  | all cs ih => exact ⟨fun i => (cs i).term.flatten, ih, rfl⟩
  | any i _ ih => exact ⟨i, ih⟩

theorem complete (g : General α) (xs : List α) (h : g.Derives xs) :
    ∃ c : Choice g, c.term.flatten = xs := by
  induction g generalizing xs with
  | leaf => exact ⟨.leaf, h.symm⟩
  | all n cs ih =>
    obtain ⟨parts, hp, rfl⟩ := h
    let pick i := Classical.choose (ih i (parts i) (hp i))
    have eq : (fun i => (pick i).term.flatten) = parts :=
      funext fun i => Classical.choose_spec (ih i (parts i) (hp i))
    exact ⟨.all pick, congrArg (fun f => (List.ofFn f).flatten) eq⟩
  | any n cs ih =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨c, hc⟩ := ih i xs hi
    exact ⟨.any i c, hc⟩

theorem singleton (t : Conj α) (xs : List α) :
    t.general.Derives xs ↔ xs = t.flatten := by
  induction t generalizing xs with
  | leaf => rfl
  | all n cs ih =>
    constructor
    · rintro ⟨parts, hp, rfl⟩
      have eq : parts = fun i => (cs i).flatten := funext fun i => (ih i _).1 (hp i)
      rw [eq]
      rfl
    · rintro rfl
      exact ⟨fun i => (cs i).flatten, fun i => (ih i _).2 rfl, rfl⟩

end Silmaril.Proofs.Prelude.LayoutTree
