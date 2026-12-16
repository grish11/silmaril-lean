module

public import Silmaril.SSA.RuleCorrespondence.Heap
public import Silmaril.SSA.BaseStructure.Thms

/-!
# Using the base heap equations

New derivations for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md`
§1.9. See `NOTICES/KrishnaswamiSSA`. Store elimination needs an
equation for the continuation under **all** contents and the same frame.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ k}
  {r s : RTm (model 𝔸) Γ k .reg} {P F : Assn (model 𝔸) Γ}

private theorem identity {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 S W}
    {Γ : Ctx S} {k : S.LTy} {A : S.CTy} (t : RTm I Γ k A) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp only [RTm.subst, Tm.subst_id, Subst.lift_id, Assn.substS_id, *]

/-- The unframed instance of the actual substitution-and-frame axiom rule. -/
theorem apply_rule (h : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) := by
  have hx : (baseSpecs 𝔸).ax L r s P := ⟨h, hr, hs⟩
  have eq := Der.ax (𝓔 := E) (Subst.id Γ) Assn.emp hx
  simpa only [identity, Assn.substS_id, LTyR.substS_id, LTyR.star_emp, SSA.Std.star_emp] using eq

/-- Syntactic endpoint typings discharge the two semantic typing requirements. -/
theorem derive {m n : Mode} {a b : E.E Γ} (h : HeapRule P r s)
    (hr : Der (baseSpecs 𝔸) E (.reg m L r P a))
    (hs : Der (baseSpecs 𝔸) E (.reg n L s P b)) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) := by
  exact apply_rule h (ValidReg.typ (base_sound hr)) (ValidReg.typ (base_sound hs))

variable {l : Tm sig .pure Γ (.base .loc)} (v : Tm sig .pure Γ (.base .val))

private theorem weaken_havoc (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model 𝔸) Γ k .reg) :
    (RTm.havoc (ptAny l) r).wk (A := .unit) = RTm.havoc (ptAny l.wk) r.wk := by
  rw [BaseStructure.wk_eq_subst, BaseStructure.subst_havoc, ← BaseStructure.wk_eq_subst]
  congr 1
  ext ⟨γ, x⟩ w
  rw [Assn.substS_ofRen]
  change (∃ u, w = Heap.single ((model 𝔸).val l _) u) ↔
    (∃ u, w = Heap.single ((model 𝔸).val l.wk _) u)
  rw [Model.val_wk', Model.renEnv_wk]

/-- Eliminate a dead store at an arbitrary typed stoup. Substitution laws
are used only to weaken the hypothesis by a name-free unit variable. -/
theorem dead_store (eff : BaseStructure.EffectSubst E)
    (h : Der (baseSpecs 𝔸) E (.eqReg L r (RTm.havoc (ptAny l) r) ((ptAny l).star F))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.write (.pair l v) r.wk) r ((ptAny l).star F)) := by
  have hw := BaseStructure.weaken_nameFree eff h .unit (fun _ => supp_punit _)
  change Der (baseSpecs 𝔸) E (.eqReg L.wk r.wk (RTm.havoc (ptAny l) r).wk ((ptAny l).star F).wk) at hw
  rw [weaken_havoc] at hw
  have hpost : (((specs 𝔸).sp SEOp.write).postAt (.pair l v) .unit).star F.wk |>.Entails
      ((ptAny l).star F).wk := by
    rw [write_postAt]
    rintro γ w ⟨a, b, ha, hb, hj⟩
    exact ⟨a, b, ⟨_, ha⟩, hb, hj⟩
  have hc := Der.congOp (Sg := baseSpecs 𝔸) (f := SEOp.write) (v := .pair l v) (v' := .pair l v)
    (F := F) .unit (fun _ => rfl) (.conseqEq hw hpost)
  change Der (baseSpecs 𝔸) E (.eqReg L _ _ ((((specs 𝔸).sp SEOp.write).preAt (.pair l v) .unit).star F)) at hc
  rw [write_preAt] at hc
  have hs := apply_rule (E := E) (.writeHavoc l v r)
    (base_sound hc).2.1.typ (base_sound h).2.1.typ
  exact hc.transReg (hs.transReg h.symmReg)

end SSA.RuleCorrespondence.Proofs
