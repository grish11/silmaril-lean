module

public import Silmaril.SSA.GradedIteration.Structure
public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms

/-!
# Bounds up to Krishnaswami's equations

The structural cost of a dead branch need not survive simplification.
Ask instead whether an equal program has the required structural bound.
-/

@[expose] public section

namespace SSA.GradedIteration.Grades

universe g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G] (d : Grades S G)
  {Γ : Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

def directAt (q : G) (a : Tm S .imp Γ A) : Prop :=
  ∃ b, Eqv b a ∧ d.direct b ≤ q

def controlAt (q : G) (t : LTm S Γ L P) : Prop :=
  ∃ s, LEqv s t ∧ d.control s ≤ q

theorem directAt_congr {a b : Tm S .imp Γ A} (q : G) (h : Eqv a b) :
    d.directAt q a ↔ d.directAt q b :=
  ⟨fun ⟨s, e, hs⟩ => ⟨s, e.trans h, hs⟩, fun ⟨s, e, hs⟩ => ⟨s, e.trans h.symm, hs⟩⟩

theorem controlAt_congr {t u : LTm S Γ L P} (q : G) (h : LEqv t u) :
    d.controlAt q t ↔ d.controlAt q u :=
  ⟨fun ⟨s, e, hs⟩ => ⟨s, e.trans h, hs⟩, fun ⟨s, e, hs⟩ => ⟨s, e.trans h.symm, hs⟩⟩

/-- The grade on a quotient hom in the native term model. -/
def generated (q : G) {X Y : Syn S} (f : (Syn.K S).Hom X Y) : Prop :=
  ∃ a, Syn.kmk a = f ∧ d.direct a ≤ q

@[simp] theorem direct_app {B : S.Ty} (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) :
    d.direct (e.app a) = d.direct a := by
  simp only [Tm.app, direct, direct_up, sup_bot_eq]

@[simp] theorem direct_inst {B : S.Ty} (a : Tm S .imp [A] B) (v : Tm S .pure Γ A) :
    d.direct (a.inst v) = d.direct a := d.direct_subst a _

end SSA.GradedIteration.Grades
