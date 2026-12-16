module

public import Silmaril.SSA.PowersetComparison.Transport.Thms

/-!
# Unit actions without a common contract

Neel Krishnaswami, *ssa-v2*, lab-assertions-powerset §§6.2, 6.5 and
7.4 (C3). See NOTICES/KrishnaswamiSSA. This variation keeps the pure
data and endpoint predicates fixed and allows the selected actions to
fault. The ordinary heap instructions can remain fixed.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts

open _root_.SSA AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)
  {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

/-- Run with new implementations and the same pure inputs. Execution
does not consult the ghost parameters of the contracts. -/
noncomputable def read (a : Actions C) (t : LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :
    Beh H (C.Exit L) :=
  (replace C a).run t (env a γ) x

/-- Fault on the varying symbols only. -/
noncomputable def probe (F : Set S.EOp) : Actions C :=
  open Classical in fun f => if f ∈ F then fun _ => ⊤ else C.impl.eop f

/-- Include both framed triples. Equality of two faults is insufficient. -/
def Universal (F : Set S.EOp) (t s : LTm S Γ L P)
    (U : C.Refine Γ P) (Q : C.Refine Γ (.lab L)) : Prop :=
  ∀ a : Actions C, (∀ f ∉ F, a f = C.impl.eop f) →
    ∀ γ x, Equal (U γ x) (read C a t γ x) (read C a s γ x) (Q γ)

/-- No returns, or one immediate return with unchanged state. -/
def quiet {X : Type} : Option X → Beh H X
  | none => ⊥
  | some y => ret y

/-- A silent back edge with an empty record of exits. -/
def spin (Γ : Ctx S) (L : S.LTy) : Lbl S Γ L (.arr .unit) := .fix .top (.snd .stoup)

/-- Normal form at an immutable input. The empty outcome set is silent divergence. -/
def normal (γ : C.Env Γ) : Option (C.Exit L) → C.Point L
  | none => ⟨spin Γ L, γ, PUnit.unit⟩
  | some y => ⟨.stoup, γ, y⟩

end Silmaril.SSA.PowersetFlowcharts
