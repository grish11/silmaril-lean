module

public import Silmaril.SSA.RuleCorrespondence.Control

/-!
# Syntactic equations for refined records

New derivations for Neel Krishnaswami's *ssa-v2*, theory §1.9.
See `NOTICES/KrishnaswamiSSA`. Extensionality introduces an arbitrary
variable. We exclude replacement in the premises used across the binder.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {k l j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  (g : EffectSubst E)

include g

private theorem extend {x : Judg I E} (h : On Sg E NoReplace x) (A : S.Ty) :
    Der Sg E (BaseStructure.wk A x) :=
  toDer (weaken g (by simp [NoReplace]) (by simp [NoReplace]) (fun h => h rfl) h A)

omit g in
private theorem record_ext {B : LTyR I Γ j} {v w : RTm I Γ l (.lab (.prod k j))}
    (hv : Der Sg E (.lab .part L v (.prod M B))) (hw : Der Sg E (.lab .part L w (.prod M B)))
    (h : Der Sg E (.eqLab L (.fst v) (.fst w) M))
    (h' : Der Sg E (.eqLab L (.snd v) (.snd w) B)) :
    Der Sg E (.eqLab L v w (.prod M B)) :=
  (Der.andEta (.pair hv.fst hv.snd) hv).symmLab.transLab
    ((Der.congPair h h').transLab (.andEta (.pair hw.fst hw.snd) hw))

omit g in
private theorem entry {A : S.Ty} (Q : Assn I (A :: Γ)) :
    Q.Entails ((Q.map (fun γ : I.env (A :: A :: Γ) => (γ.1.1, γ.2)) (fun _ _ => rfl)).subst (.var .z)) := by
  rintro ⟨γ, a⟩ w h
  change w ∈ Q.sat (γ, I.val (.var .z) (γ, a))
  rw [Model.val_var]
  exact h

private theorem ext {A : S.Ty} {v w : RTm I Γ l (.lab (.arr A))} {P : Assn I (A :: Γ)} {φ : Fx}
    (hv : On Sg E NoReplace (.lab .part L v (.arr A P φ)))
    (hw : On Sg E NoReplace (.lab .part L w (.arr A P φ)))
    (h : Der Sg E (.eqReg L.wk (.app v.wk (.var .z)) (.app w.wk (.var .z)) P)) :
    Der Sg E (.eqLab L v w (.arr A P φ)) := by
  have expansion : ∀ z : RTm I Γ l (.lab (.arr A)),
      On Sg E NoReplace (.lab .part L z (.arr A P φ)) →
      Der Sg E (.lab .part L (.lam (.app z.wk (.var .z))) (.arr A P Fx.none)) := by
    intro z hz
    have bound : φ.le (E.fx (E.par (Γ := A :: Γ))) :=
      ⟨fun h => (E.not_par .ro h).elim, fun h => (E.not_par .det h).elim, fun h => (E.not_par .nb h).elim⟩
    have jump : Der Sg E (.reg .part L.wk (.app z.wk (.var .z)) P E.par) :=
      .conseq (.app (extend g hz A) (.var .z) bound) (entry _)
    exact (Der.lam jump).subLab (.set_none _)
  have eq := arrow_ext ((toDer hv).subLab (.set_none _)) ((toDer hw).subLab (.set_none _))
    (expansion _ hv) (expansion _ hw) h
  exact .effEqLab eq rfl rfl

/-- Derive equality at the meet from the two equations, with partial
typings at the meet (these also follow by the typing rule for meet). -/
theorem record_meet (ht : On Sg E NoReplace (.lab .part L t (M.meet N)))
    (hu : On Sg E NoReplace (.lab .part L u (M.meet N)))
    (h : On Sg E NoReplace (.eqLab L t u M)) (h' : On Sg E NoReplace (.eqLab L t u N)) :
    Der Sg E (.eqLab L t u (M.meet N)) := by
  induction M with
  | top => cases N; exact toDer h
  | prod a b ih ih' =>
    cases N with
    | prod x y =>
      apply record_ext (toDer ht) (toDer hu)
      · exact ih (.fst (by simp [NoReplace]) ht) (.fst (by simp [NoReplace]) hu)
          (.congFst (by simp [NoReplace]) h) (.congFst (by simp [NoReplace]) h')
      · exact ih' (.snd (by simp [NoReplace]) ht) (.snd (by simp [NoReplace]) hu)
          (.congSnd (by simp [NoReplace]) h) (.congSnd (by simp [NoReplace]) h')
  | arr A P φ =>
    cases N with
    | arr _ Q ψ =>
      apply ext g ht hu
      exact .orEq (.conseqEq (.congApp (extend g h A) (fun _ => rfl)) (entry _))
        (.conseqEq (.congApp (extend g h' A) (fun _ => rfl)) (entry _))

/-- Derive an existential equation for any record. The witness can appear
in the entry assertions but not in either term or the stoup type. -/
theorem record_ex {A : S.Ty} {B : LTyR I (A :: Γ) k}
    (ht : On Sg E NoReplace (.lab .part L t B.ex)) (hu : On Sg E NoReplace (.lab .part L u B.ex))
    (h : On Sg E NoReplace (.eqLab L.wk t.wk u.wk B)) :
    Der Sg E (.eqLab L t u B.ex) := by
  induction B with
  | top =>
    exact (Der.topEta (toDer ht) .top).transLab (Der.topEta (toDer hu) .top).symmLab
  | prod a b ih ih' =>
    apply record_ext (toDer ht) (toDer hu)
    · exact ih (.fst (by simp [NoReplace]) ht) (.fst (by simp [NoReplace]) hu)
        (.congFst (by simp [NoReplace]) h)
    · exact ih' (.snd (by simp [NoReplace]) ht) (.snd (by simp [NoReplace]) hu)
        (.congSnd (by simp [NoReplace]) h)
  | arr C P φ =>
    apply ext g ht hu
    apply Der.exEq
    let σ : Subst Γ (C :: Γ) := Subst.ofRen Ren.wk
    have hs := toDer (on_subst g (R := NoReplace) (by simp [NoReplace]) (by simp [NoReplace])
      h σ.lift (fun e => (e rfl).elim))
    simp only [BaseStructure.subst, LTyR.substS_wk, subst_wk, LTyR.substS_arr, σ,
      LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst] at hs
    refine .conseqEq (.congApp (v := .var (.s .z)) hs (fun _ => rfl)) ?_
    rintro ⟨⟨γ, c⟩, a⟩ w hw
    change w ∈ P.sat (I.substEnv σ.lift.lift (((γ, c), a), I.val (.var (.s .z)) ((γ, c), a)))
    rw [Model.val_var, Model.substEnv_lift, Model.substEnv_lift, show σ = Subst.wk from rfl, Model.substEnv_wk]
    exact hw

end SSA.RuleCorrespondence.Proofs
