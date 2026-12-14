module

public import Silmaril.Calculi.Forth.Institution.Languages.Defs
import Mathlib.Data.List.Basic

public section
namespace Silmaril.Calculi.Forth.Institution.Proofs

open CategoryTheory Alphabet

variable {X Y : Alphabet}

theorem encode_injective (f : X ⟶ Y) (h : Function.Injective f.atom) :
    Function.Injective (encode f) := by
  apply h.list_map.prodMap
  intro s t eq
  cases s <;> cases t
  · exact congrArg Except.error (Except.error.inj eq)
  · cases eq
  · cases eq
  · exact congrArg Except.ok (h.list_map (Except.ok.inj eq))

theorem behavior_image {A B : Presentation} (f : A ⟶ B) (h : Function.Surjective f.map.atom)
    (ws : List A.sig.Word) :
    legacy.behavior B (mapCode f.map ws) = encode f.map '' legacy.behavior A ws := by
  apply Set.ext
  rintro ⟨s, o⟩
  constructor
  · intro ht
    obtain ⟨u, rfl⟩ := h.list_map s
    obtain ⟨r, hr, rfl⟩ := (Presentation.eval_map_iff f ⟨ws, u, []⟩ o).mp ht
    exact ⟨(u, r), hr, rfl⟩
  · rintro ⟨⟨u, r⟩, hr, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact (Presentation.eval_map_iff f ⟨ws, u, []⟩ _).mpr ⟨r, hr, rfl⟩

theorem hidden_map (σ : X ⟶ Y) (ws : List X.Word) :
    mapCode (Presentation.nameMap σ) (hidden ws) = hidden (mapCode σ ws) := by
  unfold hidden
  rw [Presentation.nameCode_map]
  simp only [mapCode, List.map_map]
  congr 1
  funext a
  cases a <;> rfl

end Silmaril.Calculi.Forth.Institution.Proofs
