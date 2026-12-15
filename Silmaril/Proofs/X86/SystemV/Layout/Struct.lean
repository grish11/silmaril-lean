module

public import Silmaril.X86.SystemV.Layout.Defs
import Silmaril.Prelude.CLayout.Thms

public section
namespace Silmaril.Proofs.X86.SystemV.Layout

open Silmaril.X86.SystemV

theorem ofStruct_wellFormed {n : Nat} (l : CLayout.Layout n) (h : l.kind = .struct)
    (name : String) (names : Fin n → String) (pos : ∀ i, 0 < (l.member i).size) :
    (AggregateLayout.ofStruct l h name names).WellFormed := by
  unfold AggregateLayout.WellFormed AggregateLayout.ofStruct
  refine ⟨l.alignment_pos, Nat.mod_eq_zero_of_dvd l.size_aligned, ?_, ?_⟩
  · intro field hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨pos i, (l.member i).positive, Nat.mod_eq_zero_of_dvd (l.offset_aligned i), l.bound i⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn]
    exact Or.inl (l.ordered _ h _ lt)

end Silmaril.Proofs.X86.SystemV.Layout
