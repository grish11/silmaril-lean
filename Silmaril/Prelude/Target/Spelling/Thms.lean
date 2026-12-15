module

public import Silmaril.Prelude.Target.Spelling.Defs
public import Silmaril.Prelude.Image.Partial.Thms

/-! # The two recognizers are partial inverses, with no spelling aliases. -/

public section
namespace Silmaril.Target

variable {f : Family}

@[simp] theorem fromTriple?_triple (t : X86Linux f) : fromTriple? f (triple t) = some t := by
  obtain ⟨a, v, e, h⟩ := t
  cases f <;> cases a <;> cases v <;> cases e <;> first | rfl | cases h

@[simp] theorem parse?_render (t : X86Linux f) : parse? f t.render = some t := by
  obtain ⟨a, v, e, h⟩ := t
  cases f <;> cases a <;> cases v <;> cases e <;> first | rfl | cases h

theorem fromTriple?_eq_some (r : Triple) (t : X86Linux f) :
    fromTriple? f r = some t ↔ triple t = r :=
  ⟨fun h => of_decide_eq_true (List.find?_some (p := fun x : X86Linux f => decide (triple x = r)) h),
   fun h => h ▸ fromTriple?_triple t⟩

theorem parse?_eq_some (s : String) (t : X86Linux f) :
    parse? f s = some t ↔ t.render = s :=
  ⟨fun h => of_decide_eq_true (List.find?_some (p := fun x : X86Linux f => decide (x.render = s)) h),
   fun h => h ▸ parse?_render t⟩

theorem X86Linux.triple_injective : Function.Injective (triple : X86Linux f → Triple) := by
  intro a b h
  simpa using congrArg (fromTriple? f) h

/-- A successful normalization retains every component in the original text. -/
theorem Spelling.image_iff (s : Spelling f) (r : Triple) :
    IsImage s r ↔ ∃ t : X86Linux f, t.render = s.text ∧ triple t = r := by
  change (parse? f s.text).map triple = some r ↔ _
  simp only [Option.map_eq_some_iff, parse?_eq_some]

theorem Spelling.noImage_iff (s : Spelling f) :
    NoImage Triple s ↔ s.normalize? = none := by
  rw [← canon?_eq_none_iff]
  exact Option.map_eq_none_iff

end Silmaril.Target
