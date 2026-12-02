module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs

public section

namespace Silmaril.Milawa.Level4.Wrapper.Proofs

theorem check_iff (ctx : Context) : check ctx = true ↔ Facts ctx := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩
    exact ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩
  · rintro ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩
    exact ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩

end Silmaril.Milawa.Level4.Wrapper.Proofs
