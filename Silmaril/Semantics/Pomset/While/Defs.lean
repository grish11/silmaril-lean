module

public import Silmaril.Semantics.Pomset.Defs
public import Mathlib.Order.SetNotation

/-! # Guarded control over labelled pomsets

Kavanagh–Brookes §3.2, parameterized by the label alphabet and the possible
pomsets for each guard result. No store, syntax or execution policy is fixed.
-/

@[expose] public section

namespace Silmaril.Semantics.Pomset.While

universe u v

/-- Concrete occurrence orders, before any identification by isomorphism. -/
abbrev Language (L : Type v) := Set (Pomset.{u} L)

variable {L : Type v}

/-- Both components must be chosen, even when the left has infinite carrier. -/
def seq (C D : Language.{u} L) : Language.{u} L :=
  {P | ∃ Q ∈ C, ∃ R ∈ D, P = Pomset.seq Q R}

/-- Keep both orders without imposing any cross-component edges. -/
def par (C D : Language.{u} L) : Language.{u} L :=
  {P | ∃ Q ∈ C, ∃ R ∈ D, P = Pomset.par Q R}

def branch (g : Bool → Language.{u} L) (C D : Language.{u} L) : Language.{u} L :=
  seq (g true) C ∪ seq (g false) D

/-- Number of true choices before the false choice. A body may itself be infinite. -/
def unroll (g : Bool → Language.{u} L) (C : Language.{u} L) : ℕ → Language.{u} L
  | 0 => g false
  | n + 1 => seq (g true) (seq C (unroll g C n))

/-- All choices are supplied. Only blocks with finite predecessors survive. -/
def unrollOmega (g : Bool → Language.{u} L) (C : Language.{u} L) : Language.{u} L :=
  {P | ∃ B K : ℕ → Pomset.{u} L, (∀ n, B n ∈ g true) ∧ (∀ n, K n ∈ C) ∧
    P = omegaSeq fun n => Pomset.seq (B n) (K n)}

def loop (g : Bool → Language.{u} L) (C : Language.{u} L) : Language.{u} L :=
  (⋃ n, unroll g C n) ∪ unrollOmega g C

end Silmaril.Semantics.Pomset.While
