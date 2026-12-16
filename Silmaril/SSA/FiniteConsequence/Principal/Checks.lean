module

import Silmaril.SSA.FiniteConsequence.Principal.Thms
import Silmaril.SSA.FiniteConsequence.Separation

/-! # Clients at the unchanged signature of the one-premise example -/

open Filter Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.FiniteConsequence Freeze Principal

universe u

example (p : Silmaril.SSA.CalculusInstitution.Sentence
    (Silmaril.SSA.CalculusInstitution.direct .imp) signature)
    (h : (monadic (Type u)).Entails ∅ p) : (categorical (Type u)).Sat witness p :=
  valid witness.interp p h

example (s : Bounds witness.{u}.interp) :
    (realizeAt witness.interp s).interp.base = witness.{u}.interp.base := sorts _ _

private abbrev I : SSA.Interp signature ideals.{u} := witness.interp

example : ∀ᶠ s : Bounds I.{u} in atTop,
    ¬ (monadic (Type u)).Sat (realizeAt witness.interp s) rewrite ∧
    ¬ (monadic (Type u)).Sat (realizeAt witness.interp s) invariant :=
  (eventually_refutes I rewrite witness_fails).mono fun _ h =>
    ⟨h, fun t => h (monadic_entails _ (fun _ e => (Set.mem_singleton_iff.mp e).symm ▸ t))⟩
