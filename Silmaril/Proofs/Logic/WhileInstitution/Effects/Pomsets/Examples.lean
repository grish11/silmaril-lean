module

import Silmaril.Logic.WhileInstitution.Effects.Pomsets.Thms

/-! # The same tagged accesses in list order and in parallel -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Effects.Pomsets.Examples

open Silmaril.Semantics Silmaril.Logic.WhileInstitution.Effects.Pomsets

def writer : Access Bool Unit := ⟨false, (), .write⟩
def reader : Access Bool Unit := ⟨true, (), .read⟩

def chain := Pomset.ofList [some writer, none, some reader]
def w : Occurrence id chain := ⟨(0 : Fin 3), writer, rfl⟩
def r : Occurrence id chain := ⟨(2 : Fin 3), reader, rfl⟩

theorem silent_omitted (e : Occurrence id chain) : e.event ≠ (1 : Fin 3) := by
  intro h
  have hd := e.decoded
  rw [h] at hd
  cases hd

theorem ordered :
    (execution id chain).Accesses .write () ∧ (execution id chain).Accesses .read () ∧
    (execution id chain).before w r ∧ ¬ (execution id chain).Race () :=
  ⟨⟨w, rfl, rfl⟩, ⟨r, rfl, rfl⟩,
   before_via w r (1 : Fin 3) (Nat.lt_succ_self 0) (Nat.lt_succ_self 1),
   no_race_of_linear (Pomset.isLinear_ofList _)⟩

def fork : Pomset.{0} (Option (Access Bool Unit)) :=
  (Pomset.single (some writer)).par (Pomset.single (some reader))

theorem parallel_race : (execution id fork).Race () :=
  ⟨⟨.inl .unit, writer, rfl⟩, ⟨.inr .unit, reader, rfl⟩,
   ⟨rfl, rfl, .inl rfl⟩, Bool.false_ne_true, id, id⟩

end Silmaril.Proofs.Logic.WhileInstitution.Effects.Pomsets.Examples
