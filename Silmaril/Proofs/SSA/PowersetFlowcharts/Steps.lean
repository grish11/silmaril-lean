module

public import Silmaril.SSA.PowersetFlowcharts.Defs
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison
open Silmaril.Relational.UB

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {L M E N : S.LTy} {Γ : Ctx S} {P : S.CTy} {γ : C.Env Γ} {x : C.Arg P}

/-- Reduce to a point in every refinement that admits the target. -/
structure Red (p q : C.Point L) : Prop where
  run : ∀ {U Q}, q.der U Q → C.EqDer C.noSchemas false true p q U Q

variable {p q r : C.Point L}

theorem Red.refl (p : C.Point L) : Red p p := ⟨fun h => .refl h⟩

theorem Red.trans (a : Red p q) (b : Red q r) : Red p r :=
  ⟨fun h => .trans (a.run (Spec.eqder_typed (b.run h)).1) (b.run h)⟩

theorem ofStep (a : Spec.Step p q) : Red p q :=
  ⟨fun h => .step a ((Spec.step_der a _ _).mpr h)⟩

theorem drop {A : S.Ty} (k : Lbl S Γ E L) (y : C.Exit L) (a : C.impl.ty A) :
    Red (C := C) ⟨k.wk, (γ, a), y⟩ ⟨k, γ, y⟩ := by
  have step := Spec.Step.ren (C := C) (γ := (γ, a)) (x := y) (Ren.wk (A := A)) k
  rw [Interp.ren_wk] at step
  exact ofStep step

def target (γ : C.Env Γ) (k : Lbl S Γ E L) : Option (C.Exit L) → C.Point E
  | some y => ⟨k, γ, y⟩
  | none => normal C γ none

theorem target_wk {A : S.Ty} (k : Lbl S Γ E L) (o : Option (C.Exit L)) (a : C.impl.ty A) :
    Red (target (C := C) (γ, a) (k.wk (B := A)) o) (target γ k o) := by
  cases o with
  | some y => exact drop k y a
  | none => exact drop (spin Γ E) PUnit.unit a

/-- Allow any continuation for an exit in the inductive argument. -/
def Routes (t : LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) (o : Option (C.Exit L)) : Prop :=
  ∀ {E} (k : Lbl S Γ E L), Red (C := C) ⟨t.ssubst k, γ, x⟩ (target γ k o)

theorem Routes.direct {t : LTm S Γ L P} {o : Option (C.Exit L)} (h : Routes t γ x o) :
    Red ⟨t, γ, x⟩ (normal C γ o) := by
  have k := h LTm.stoup
  rw [LTm.ssubst_stoup] at k
  cases o <;> exact k

theorem spin_typed {U Q} : (normal C γ (L := L) none).der U Q :=
  Spec.Der.fix (fun _ => ∅) (fun _ => U) (fun y => y.elim)
    (fun z => .snd (Spec.Der.stoup (C := C) (γ := γ) (L := .prod .top (.arr .unit))
      (x := Sum.inr z) (Q := Sum.elim (fun _ => ∅) (fun _ => U))))

/-- Map any record of loop labels to silent divergence. -/
def sink (Γ : Ctx S) (L : S.LTy) : (M : S.LTy) → Lbl S Γ L M
  | .top => .top
  | .arr A => .lam (.app (spin (A :: Γ) L) .unit)
  | .prod E N => .pair (sink Γ L E) (sink Γ L N)

theorem sink_subst (M : S.LTy) (k : Lbl S Γ E L) :
    (sink Γ L M).ssubst k = sink Γ E M := by
  induction M with
  | top | arr _ => rfl
  | prod _ _ l r => simp only [sink, LTm.ssubst, l, r]

theorem sink_red (M : S.LTy) (a : C.Exit M) :
    Red (C := C) ⟨sink Γ L M, γ, a⟩ (normal C γ none) := by
  induction M with
  | top => exact a.elim
  | arr A =>
    exact (ofStep (.lam _)).trans ((ofStep (.app _ _)).trans (drop (spin Γ L) PUnit.unit a))
  | prod _ _ l r =>
    cases a with
    | inl y => exact (ofStep (.left _ _)).trans (l y)
    | inr y => exact (ofStep (.right _ _)).trans (r y)

end Silmaril.SSA.PowersetFlowcharts.Proofs
