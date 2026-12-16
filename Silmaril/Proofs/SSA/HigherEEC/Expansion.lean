module

public import Silmaril.SSA.HigherEEC.Symbols
public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Thms

public section

namespace Silmaril.Proofs.SSA.HigherEEC.Expansion

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open _root_.SSA (Sig Model Distributive ElgotModel HEqV)
open _root_.SSA.EEC (Interp Ctx Stoup Var Val Cmp VTy CTy RTy LTy ofTy)
open _root_.SSA.Model (Copow HEqC)
open Silmaril.SSA.HigherEEC Silmaril.SSA.HigherEEC.Expansion
open Silmaril.SSA.StrongIndexed.Closed (unc unc_comp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)

private theorem vObj (A : VTy S.Base) : vt I (ofValue A) = I.vt A := valObj_ofValue _ _ _
private theorem cObj (P : CTy S.Base) : ct I (ofComputation P) = I.ct P := compObj_ofComputation _ _ _

private theorem retObj (p : RTy S.Base) : ct I (retPorts p).returns = I.ct p.toC :=
  (congrArg (ct I) (returns_eq p)).trans (cObj I _)

private theorem labObj (p : LTy S.Base) : ct I (labPorts p).labels = I.ct p.toC :=
  (congrArg (ct I) (labels_eq p)).trans (cObj I _)

private theorem retPay : (p : RTy S.Base) → vt I (retPorts p).payload = I.vt p.car
  | .ret a => vObj I a
  | .oplus p q => congrArg₂ Distributive.sum (retPay p) (retPay q)
  | .empty => rfl

private theorem labPay : (p : LTy S.Base) → vt I (labPorts p).payload = I.vt p.car
  | .arr a => vObj I a
  | .with_ p q => congrArg₂ Distributive.sum (labPay p) (labPay q)
  | .top => rfl

private theorem retData : (p : RTy S.Base) →
    HEq (Ports.ret (ground N I.base) (retPorts p)) (I.ret p)
  | .ret a => Copow.free_heq _ _ (vObj I a)
  | .oplus p q =>
    Copow.sum_heq (retPay I p) (retPay I q) (retObj I p) (retObj I q) (retData p) (retData q)
  | .empty => HEq.rfl

private theorem labData : (p : LTy S.Base) →
    HEq (Ports.lab (ground N I.base) (labPorts p)) (I.lab p)
  | .arr a => Copow.free_heq N.toModel.dual _ (vObj I a)
  | .with_ p q =>
    Copow.sum_heq (M := N.toModel.dual) (labPay I p) (labPay I q) (labObj I p) (labObj I q)
      (labData p) (labData q)
  | .top => HEq.rfl

private theorem iterAt_agrees {X : Value S.Base} {P Q : Computation S.Base} {Γ : V}
    (p q : RTy S.Base) (hp : (retPorts p).returns = P) (hq : (retPorts q).returns = Q)
    {t : Code S X (.hom P (.sum Q P))}
    {u : Γ ⟶ N.hom (I.ct p.toC) (N.coprod (I.ct q.toC) (I.ct p.toC))}
    (h : N.toModel.HEqC (run I t) u) :
    N.toModel.HEqC (run I (iterAt (retPorts p) (retPorts q) hp hq t)) (I.it p q u) := by
  subst P Q
  exact HEqC.it N.itD (retPay I p) (retPay I q) (retObj I q) (retData I p) (retData I q) h

private theorem fixAt_agrees {X : Value S.Base} {P Q : Computation S.Base} {Γ : V}
    (p q : LTy S.Base) (hp : (labPorts p).labels = P) (hq : (labPorts q).labels = Q)
    {t : Code S X (.hom (.prod P Q) Q)}
    {u : Γ ⟶ N.hom (N.prod (I.ct p.toC) (I.ct q.toC)) (I.ct q.toC)}
    (h : N.toModel.HEqC (run I t) u) :
    N.toModel.HEqC (run I (fixAt (labPorts p) (labPorts q) hp hq t)) (I.fx p q u) := by
  subst P Q
  exact HEqC.ofDual (HEqC.it (M := N.toModel.dual) N.itL
    (labPay I q) (labPay I p) (labObj I p) (labData I q) (labData I p) h.dual)

private theorem lookup_agrees : {Γ : Ctx S} → {A : VTy S.Base} → (x : Var Γ A) →
    HEqV (run I (lookup x)) (I.var x)
  | _ :: Γ, A, .z => HEqV.snd (context_eq I Γ) (vObj I A)
  | A :: Γ, _, .s i => (HEqV.fst (context_eq I Γ) (vObj I A)).comp (lookup_agrees i)

omit [Distributive V] in
private theorem apply_arrow {Γ A B : V} (f : A ⟶ B) (a : Γ ⟶ A) :
    lift (𝟙 Γ) a ≫ unc Γ A B (toUnit Γ ≫ (unc _ A B).symm ((λ_ A).hom ≫ f)) = a ≫ f := by
  rw [unc_comp, Equiv.apply_symm_apply, leftUnitor_hom, whiskerRight_snd_assoc, lift_snd_assoc]

private theorem call_agrees {X : Value S.Base} {Γ : V} {A B : VTy S.Base}
    (c : Symbol S (.fn (ofValue A) (ofValue B))) (f : I.vt A ⟶ I.vt B)
    (hc : symbols I c = arrow N I.base A B f) {v : Code S X (ofValue A)} {a : Γ ⟶ I.vt A}
    (ha : HEqV (run I v) a) : HEqV (run I (.app (.const c) v)) (a ≫ f) := by
  change HEqV (lift (𝟙 _) (run I v) ≫ unc _ _ _ (toUnit _ ≫ symbols I c)) _
  rw [hc]
  let g := move (vObj I A) (vObj I B) f
  change HEqV (lift (𝟙 _) (run I v) ≫ unc _ _ _ (toUnit _ ≫ (unc _ _ _).symm ((λ_ _).hom ≫ g))) _
  rw [apply_arrow]
  exact ha.comp ⟨vObj I A, vObj I B, cast_heq _ _⟩

end Silmaril.Proofs.SSA.HigherEEC.Expansion
