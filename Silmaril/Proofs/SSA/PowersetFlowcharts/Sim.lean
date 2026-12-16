module

public import Silmaril.Proofs.SSA.PowersetFlowcharts.Steps

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison
open Silmaril.Relational.UB

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {L M E N : S.LTy} {Γ : Ctx S} {P : S.CTy} {γ : C.Env Γ} {x : C.Arg P}

variable {s : Lbl S Γ L E} {t : Lbl S Γ (.prod E M) M} {a : C.Exit M}

/-- On a set closed under silent back edges, simulate into the empty
record. The simulator itself diverges, which §4.6 allows. -/
theorem silent_loop (D : C.Exit M → Prop)
    (h : ∀ y, D y → ∃ z, D z ∧ Routes t γ y (some (Sum.inr z)))
    (ha : D a) :
    Red (C := C) ⟨.fix s t, γ, a⟩ (normal C γ none) := by
  classical
  constructor
  intro U Q _
  let I : Post H (C.Exit M) := fun y => if D y then U else ∅
  let K : Post H (C.Exit E) := fun _ => ∅
  let J : Post H (C.Exit .top) := fun _ => ∅
  let m : Lbl S Γ .top M := sink Γ .top M
  let d : Lbl S Γ (.prod E .top) .top := .top
  have tm : ∀ y, C.Der false m γ y (I y) J := fun y =>
    (Spec.eqder_typed ((sink_red M y).run spin_typed)).1
  have tt : ∀ y, C.Der false t γ y (I y) (Sum.elim K I) := by
    intro y
    by_cases hy : D y
    · obtain ⟨z, hz, r⟩ := h y hy
      have iz : I y = I z := by simp [I, hy, hz]
      rw [iz]
      exact (Spec.eqder_typed (r.direct.run (Spec.Der.stoup (C := C) (L := .prod E M)
        (γ := γ) (x := Sum.inr z) (Q := Sum.elim K I)))).1
    · rw [show I y = ∅ from ite_eq_right hy]
      exact .cover (by simp)
  have square : ∀ y, C.EqDer C.noSchemas false true
      ⟨t.ssubst (Spec.back m), γ, y⟩ ⟨m.ssubst d, γ, y⟩ (I y) (Sum.elim K J) := by
    intro y
    by_cases hy : D y
    · obtain ⟨z, _, r⟩ := h y hy
      have red : Red (C := C) ⟨(Spec.back (K := E) m), γ, Sum.inr z⟩ (normal C γ none) := by
        refine (ofStep (.right _ _)).trans ?_
        rw [show m.ssubst (.snd .stoup) = sink Γ (.prod E .top) M from sink_subst M _]
        exact sink_red M z
      have lhs := (r (Spec.back m)).trans red
      rw [show m.ssubst d = sink Γ (.prod E .top) M from sink_subst M _]
      exact .trans (lhs.run spin_typed) (.symm ((sink_red M y).run spin_typed))
    · rw [show I y = ∅ from ite_eq_right hy]
      exact .cover (by simp)
  have sim : C.EqDer C.noSchemas false true ⟨.fix s t, γ, a⟩
      ⟨m.ssubst (.fix s d), γ, a⟩ (I a) Q :=
    .sim K I J (fun _ => .cover fun _ k => k.elim) tt (fun y => y.elim) tm square
  rw [show I a = U from ite_eq_left ha, show m.ssubst (.fix s d) = sink Γ L M from sink_subst M _] at sim
  exact .trans sim ((sink_red M a).run spin_typed)

end Silmaril.SSA.PowersetFlowcharts.Proofs
