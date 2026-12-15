module

public import Silmaril.Semantics.SparcTso.Execution.Defs

/-!
# Observing a program by phased executions

Kavanagh–Brookes v4 §3.6, `ms.tex` lines 956–966. Instantiate `D` with
`p.ptso` for either command language, or with a singleton for one pomset.
Keep the initial state explicit and identify projected pomsets up to isomorphism.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso.Phased

universe v w
variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- The underlying pomset of the phases belongs to the denotation up to isomorphism. -/
def ProjectsTo (E : EPomset Loc Val (BState Loc Val)) (D : Set (TPomset Loc Val)) : Prop :=
  ∃ P ∈ D, Nonempty (Pomset.Iso (proj E) P)

/-- Literal coinductive reading of execution from a state, restricted to `D`. -/
def executionsFrom (D : Set (TPomset Loc Val)) (σ : BState Loc Val) :
    Set (EPomset Loc Val (BState Loc Val)) :=
  {E | TsoPhasedFrom σ E ∧ ProjectsTo E D}

/-- Finite nonempty or ω-indexed chains, restricted to the same denotation. -/
def chainsFrom (D : Set (TPomset Loc Val)) (σ : BState Loc Val) :
    Set (EPomset Loc Val (BState Loc Val)) :=
  {E | TsoPhasedSeq σ E ∧ ProjectsTo E D}

end Silmaril.Semantics.SparcTso.Phased
