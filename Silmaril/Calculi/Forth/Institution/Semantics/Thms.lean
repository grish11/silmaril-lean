module

public import Silmaril.Calculi.Forth.Institution.Semantics.Factorization
import Silmaril.Proofs.Calculi.Forth.Institution.Semantics

/-! # Full finite observations and composition of Forth code -/

public section
namespace Silmaril.Calculi.Forth.Institution.Model

open CategoryTheory Effects

variable {X : Alphabet} (M : Model X System.sig) (p q : List X.Word)

theorem finite_le_iff :
    M.Sat finite (.le p q) ↔ (M.finiteFunctor.map (arrow p)).rel ⊆
      (M.finiteFunctor.map (arrow q)).rel :=
  Proofs.finite_le_iff M p q

/-- Full observational equality is the kernel of the relational functor. -/
theorem finite_eq_iff :
    M.Sat finite (.eq p q) ↔ M.finiteFunctor.map (arrow p) = M.finiteFunctor.map (arrow q) :=
  Proofs.finite_eq_iff M p q

/-- Split and join finite executions under any public alphabet interpretation.
A fault from the first block bypasses the second, retaining the exact store. -/
theorem finite_append (s : M.target.Store) (o : M.target.Reply) :
    (s, o) ∈ M.behavior finite (p ++ q) ↔
      (∃ t, (s, .ok t) ∈ M.behavior finite p ∧ (t, o) ∈ M.behavior finite q) ∨
      (∃ e t, (s, .error e t) ∈ M.behavior finite p ∧ Reply.error e t = o) :=
  Proofs.finite_append M p q s o

variable {p q} {p' q' : List X.Word}

theorem finite_eq_append (hp : M.Sat finite (.eq p p')) (hq : M.Sat finite (.eq q q')) :
    M.Sat finite (.eq (p ++ q) (p' ++ q')) := by
  rw [M.finite_eq_iff, map_append, map_append, (M.finite_eq_iff _ _).mp hp,
    (M.finite_eq_iff _ _).mp hq]

theorem finite_le_append (hp : M.Sat finite (.le p p')) (hq : M.Sat finite (.le q q')) :
    M.Sat finite (.le (p ++ q) (p' ++ q')) := by
  rw [M.finite_le_iff, map_append, map_append]
  exact fun _ ⟨t, a, b⟩ => ⟨t, (M.finite_le_iff _ _).mp hp a, (M.finite_le_iff _ _).mp hq b⟩

end Silmaril.Calculi.Forth.Institution.Model
