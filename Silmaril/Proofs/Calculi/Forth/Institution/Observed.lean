module

public import Silmaril.Calculi.Forth.Institution.Observed.Defs

public section
namespace Silmaril.Calculi.Forth.Institution.Proofs

open Effects

theorem behavior_lift {X : Alphabet} (M : Model X Presentation.sig) (ws : List X.Word) :
    M.lift.behavior stackOnly ws = M.behavior legacy ws := by
  apply Set.ext
  rintro ⟨s, o⟩
  let c := Config.start (Alphabet.mapCode M.names ws) s ()
  constructor
  · rintro ⟨⟨⟨s', ⟨⟩⟩, t⟩, run, eq⟩
    obtain ⟨eqs, eqo⟩ := Prod.mk.inj eq
    change s' = s at eqs
    subst s'
    exact (eval_ofMachine M.target.machine c o).mpr ⟨t, run, eqo⟩
  · intro h
    obtain ⟨t, run, eq⟩ := (eval_ofMachine M.target.machine c o).mp h
    exact ⟨(⟨s, ()⟩, t), run, congrArg (Prod.mk s) eq⟩

end Silmaril.Calculi.Forth.Institution.Proofs
