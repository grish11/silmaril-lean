module

public import Silmaril.SSA.AssertionPowerset.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/-! # Framed semantics of Neel Krishnaswami's assertion powersets (§§6.1, 6.3, 6.5) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB
open SSA.SepAlg

universe u
variable {H X : Type u} [SSA.SepAlg H]

/-- An exit-indexed postcondition. Currying identifies it with a subset of X × H. -/
abbrev Post (H X : Type u) := X → Set H

/-- Frame-preserving liberal precondition. The same frame must survive all outcomes. -/
def wp (c : Beh H X) (Q : Post H X) : Set H :=
  {h | ∀ g w, Join h g w → Catastrophic.wp
    (fun p => ∃ h', h' ∈ Q p.1 ∧ Join h' g p.2) (c w)}

def Triple (S : Set H) (c : Beh H X) (Q : Post H X) : Prop := S ⊆ wp c Q

/-- Agreement is tested on every extension of a heap in the precondition. -/
def Agree (S : Set H) (c d : Beh H X) : Prop :=
  ∀ h ∈ S, ∀ g w, Join h g w → c w = d w

/-- Refined equality includes typing of both sides. -/
def Equal (S : Set H) (c d : Beh H X) (Q : Post H X) : Prop :=
  Triple S c Q ∧ Triple S d Q ∧ Agree S c d

def wand (P Q : Set H) : Set H := {h | ∀ g ∈ P, ∀ w, Join h g w → w ∈ Q}

end Silmaril.SSA.AssertionPowerset
