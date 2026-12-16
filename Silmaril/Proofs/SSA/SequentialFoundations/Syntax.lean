module

public import Silmaril.SSA.SequentialFoundations.Syntax.Defs

/-! # Recovery of terms in Neel Krishnaswami's syntactic model -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig} {Γ : Ctx S} {A B : Syn S}

/-- Type interpretation in the syntactic model is propositionally the identity. -/
theorem type_eq (A : Syn S) : A = Syn.ty A := by
  induction A with
  | base _ | zero | unit => rfl
  | prod _ _ a b => exact congrArg₂ Ty.prod a b
  | sum _ _ a b => exact congrArg₂ Ty.sum a b

/-- Faithfulness here uses the definition of the pure quotient by subsumed equations. -/
theorem pure_injective : Function.Injective ((Syn.K S).pure : (A ⟶ B) → Syn.KHom S A B) := by
  intro f g eq
  induction f using Syn.ind with | h f => ?_
  induction g using Syn.ind with | h g => ?_
  exact Syn.mk_eq_mk.mpr (Syn.kmk_eq_kmk.mp eq)

theorem interpP_iff (v w : Tm S .pure Γ A) :
    (Syn.interp S).interpP v = (Syn.interp S).interpP w ↔ PEqv v w := by
  have h := Syn.interp_eq_iff (a := v.up) (a' := w.up)
  rw [Interp.interp_up, Interp.interp_up, pure_injective.eq_iff] at h
  exact h

theorem interpP_decode (v : Tm S .pure Γ A) :
    (Syn.interp S).interpP v ≫ (typeIso A).inv = Syn.mk (v.subst (Syn.unpackAt (.var .z))) := by
  rw [Syn.interpP_eq]
  exact Syn.mk_eq_mk.mpr (Syn.dec_enc_inst _)

private theorem enc_product (A B : Syn S) :
    (typeIso (A ⊗ B)).hom =
      lift (fst A B ≫ (typeIso A).hom) (snd A B ≫ (typeIso B).hom) := rfl

private theorem enc_sum (A B : Syn S) :
    (typeIso (A ⊕ₒ B)).hom = Distributive.desc
      ((typeIso A).hom ≫ Distributive.inl (Syn.ty A) (Syn.ty B))
      ((typeIso B).hom ≫ Distributive.inr (Syn.ty A) (Syn.ty B)) := by
  apply Distributive.desc_ext
  · rw [Distributive.inl_desc]
    simp only [typeIso, Syn.inl_eq, Syn.mk_comp_mk, Syn.mk_eq_mk]
    have h := Syn.enc_inl (B := B) (.var .z : Tm S .pure [A] A)
    simp only [tmnorm] at h ⊢
    exact h
  · rw [Distributive.inr_desc]
    simp only [typeIso, Syn.inr_eq, Syn.mk_comp_mk, Syn.mk_eq_mk]
    have h := Syn.enc_inr (A := A) (.var .z : Tm S .pure [B] B)
    simp only [tmnorm] at h ⊢
    exact h

private theorem product_eqToHom {A' B' : Syn S} (a : A = A') (b : B = B') :
    lift (fst A B ≫ eqToHom a) (snd A B ≫ eqToHom b) =
      eqToHom (congrArg₂ (fun X Y : Syn S => X ⊗ Y) a b) := by
  subst A'; subst B'; simp

private theorem sum_eqToHom {A' B' : Syn S} (a : A = A') (b : B = B') :
    Distributive.desc (eqToHom a ≫ Distributive.inl A' B') (eqToHom b ≫ Distributive.inr A' B') =
      eqToHom (congrArg₂ (fun X Y : Syn S => X ⊕ₒ Y) a b) := by
  subst A'; subst B'; apply Distributive.desc_ext <;> simp

/-- The inverse terms implement transport, with no hidden automorphism of the syntax. -/
theorem typeIso_eq (A : Syn S) : typeIso A = eqToIso (type_eq A) := by
  apply Iso.ext
  change (typeIso A).hom = eqToHom (type_eq A)
  induction A with
  | base _ | unit | zero => rfl
  | prod A B ih ik =>
    rw [show (typeIso (Ty.prod A B)).hom = _ from enc_product A B, ih, ik]
    exact product_eqToHom (type_eq A) (type_eq B)
  | sum A B ih ik =>
    rw [show (typeIso (Ty.sum A B)).hom = _ from enc_sum A B, ih, ik]
    exact sum_eqToHom (type_eq A) (type_eq B)

private theorem app_transport (e : A = B) (v : Tm S .pure [A] B)
    (h : Syn.mk v = eqToHom e) {X : Syn S} (a : Tm S .imp [X] A) :
    HEq (Syn.kmk (v.app a)) (Syn.kmk a) := by
  subst B
  have q : PEqv v (.var .z) := Syn.mk_eq_mk.mp h
  exact heq_of_eq (Syn.kmk_eq_kmk.mpr ((Eqv.app_congr_left q a).trans (Eqv.app_var a)))

/-- The packed term itself gives the denotation, after transport of the result type. -/
theorem interp_packed (a : Tm S .imp Γ A) :
    HEq ((Syn.interp S).interp a) (Syn.kmk (a.subst (Syn.unpackAt (.var .z)))) := by
  rw [Syn.interp_eq]
  exact app_transport (type_eq A) (Syn.enc A)
    (congrArg Iso.hom (typeIso_eq A)) (a.subst (Syn.unpackAt (.var .z)))

theorem interpP_packed (v : Tm S .pure Γ A) :
    HEq ((Syn.interp S).interpP v) (Syn.mk (v.subst (Syn.unpackAt (.var .z)))) := by
  rw [← interpP_decode, typeIso_eq]
  exact (comp_eqToHom_heq _ (type_eq A).symm).symm

private theorem eop_transport (f : S.EOp) {X : Syn S} (e : X = (S.esrc f : Syn S))
    (v : Tm S .pure [X] (S.esrc f)) (h : Syn.mk v = eqToHom e) :
    HEq (Syn.kmk (.eop f v.up)) (Syn.kmk (.eop f (.var .z) : Tm S .imp [S.esrc f] _)) := by
  subst X
  have q : PEqv v (.var .z) := Syn.mk_eq_mk.mp h
  exact heq_of_eq (Syn.kmk_eq_kmk.mpr (Eqv.eop_congr f (by simpa only [PEqv, tmnorm] using q)))

/-- A primitive effect denotes its own one-variable application. -/
theorem interp_eop (f : S.EOp) :
    HEq ((Syn.interp S).eop f) (Syn.kmk (.eop f (.var .z) : Tm S .imp [S.esrc f] _)) := by
  exact (app_transport (type_eq (S.etrg f)) (Syn.enc (S.etrg f))
    (congrArg Iso.hom (typeIso_eq (S.etrg f))) (.eop f (Syn.dec (S.esrc f)).up)).trans
      (eop_transport f (type_eq (S.esrc f)).symm (Syn.dec (S.esrc f))
        (congrArg Iso.inv (typeIso_eq (S.esrc f))))

theorem interp_pop (p : S.POp) :
    HEq ((Syn.interp S).pop p) (Syn.mk (.pop p (.var .z) : Tm S .pure [S.psrc p] _)) := by
  let f := Syn.mk (.pop p (.var .z) : Tm S .pure [S.psrc p] _)
  have h : (Syn.interp S).pop p = ((typeIso (S.psrc p)).inv ≫ f) ≫ (typeIso (S.ptrg p)).hom := by
    simp only [typeIso, f, Syn.mk_comp_mk, tmnorm]
  rw [h, typeIso_eq, typeIso_eq]
  exact (comp_eqToHom_heq _ (type_eq (S.ptrg p))).trans (eqToHom_comp_heq f (type_eq (S.psrc p)).symm)

end SSA.SequentialFoundations.Proofs
