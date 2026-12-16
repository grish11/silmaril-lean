module

public import Silmaril.SSA.RuleCorrespondence.Derived
public import Silmaril.SSA.RuleCorrespondence.Reset

/-!
# Recovering heap rules from the ghost equations

New derivations of Neel Krishnaswami's *ssa-v2*, theory §1.9.
See `NOTICES/KrishnaswamiSSA`. These proofs do not invoke the
direct read, same-value write or allocation/free schema.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Nom SepAlg Ref SSA.Std BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ k} {P F : Assn (model 𝔸) Γ}
  {a b c : E.E Γ} {l : Tm sig .pure Γ (.base SBase.loc)} {v : Tm sig .pure Γ (.base .val)}
  {r : RTm (model 𝔸) Γ k .reg}

/-- Recover read from read/observe and the functional observation rule. -/
theorem read_via_observe {t : RTm (model 𝔸) (.base .val :: Γ) k .reg}
    (owned : P.Entails ((pt l v).star .top))
    (hd : Der (baseSpecs 𝔸) E (.reg .part L (.op SEOp.read l t) P a))
    (ho : Der (baseSpecs 𝔸) E (.reg .part L (.observe (.base .val) (pt l.wk (.var .z)) t) P b))
    (hc : Der (baseSpecs 𝔸) E (.reg .part L (t.subst₁ v) P c)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.read l t) (t.subst₁ v) P) := by
  apply (derive (.readObserve l t) hd ho).transReg
  refine Der.observeLaw v t ?_ ?_ ho hc
  · intro γ
    rw [fam_pt_val]
    exact ptValF_functional _
  · intro γ w hw
    obtain ⟨x, y, hx, hy, hj⟩ := owned γ hw
    refine ⟨x, y, ?_, hy, hj⟩
    change x ∈ ((pt l.wk (.var .z)).fam γ).sat ((model 𝔸).val v γ)
    rw [fam_pt_val]
    exact hx

private theorem any_precise (l : Tm sig .pure Γ (.base SBase.loc)) :
    Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := 𝔸) l) := by
  intro γ
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

private theorem exact_precise (l : Tm sig .pure Γ (.base SBase.loc)) (v : Tm sig .pure Γ (.base .val)) :
    Silmaril.SSA.FixIgnores.Precise (pt (𝔸 := 𝔸) l v) := by
  intro γ w x h y h' a b j j' hh hh'
  exact any_precise l γ j j' ⟨_, hh⟩ ⟨_, hh'⟩

/-- Recover a same-value write on a known cell and arbitrary frame.
Refill with the specified value, then cancel a strictly exact havoc. -/
theorem same_via_refill (g : EffectSubst E)
    (hr : Der (baseSpecs 𝔸) E (.reg .part L r ((pt l v).star F) c)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.write (.pair l v) r.wk) r ((pt l v).star F)) := by
  have e : ((pt (𝔸 := 𝔸) l v).star F).Entails ((ptAny l).star F) := by
    rintro γ w ⟨x, y, hx, hy, hj⟩
    exact ⟨x, y, ⟨_, hx⟩, hy, hj⟩
  have hw := weaken_nameFree g hr .unit supp_punit
  change Der _ E (.reg .part L.wk r.wk ((pt l v).wk.star F.wk) (E.wk c)) at hw
  have hd : Der (baseSpecs 𝔸) E (.reg .part L (.op SEOp.write (.pair l v) r.wk)
      ((ptAny l).star F) (E.seq (E.act SEOp.write (.pair l v)) c)) := by
    rw [← write_postAt l v .unit] at hw
    rw [← write_preAt l v .unit]
    exact Der.op (Sg := baseSpecs 𝔸) (f := SEOp.write) (.pair l v) .unit hw
  have hw' := weaken_nameFree g hw .unit supp_punit
  have inhale := Der.inhale (P := (pt l v).wk.wk) (F := F.wk) (ε := E.wk c) hw'
  rw [← wk_inhale_seq g] at inhale
  have he := (Der.exhale (F := F) .unit (any_precise l) (inhale.conseq (fun _ _ hx => hx.1))).conseq e
  have hs := hr
  rw [SSA.Std.star_comm] at hs
  have hh := ResourceLaws.havoc_typed g (exact_precise l v) hs
  rw [SSA.Std.star_comm] at hh
  have erase := Der.exhaleWeaken (P := (pt l v).wk) (P' := (ptAny l).wk) (F := F) .unit _ (fun _ _ hx => ⟨_, hx⟩)
    (any_precise l) he hh
  exact (derive (.writeRefill l v r) (hd.conseq e) he).transReg
    (erase.transReg (.exhaleInhale r (fun _ _ hx _ hy => hx.trans hy.symm) hh hr))

private theorem free_exact (g : EffectSubst E)
    (l : Tm sig .pure Γ (.base SBase.loc)) (v : Tm sig .pure Γ (.base .val))
    (hr : Der (baseSpecs 𝔸) E (.reg .part L r F c)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.free l r.wk)
      (.exhale .unit (pt l v).wk r.wk) ((pt l v).star F)) := by
  have hw := weaken_nameFree g hr .unit (fun _ => supp_punit _)
  change Der (baseSpecs 𝔸) E (.reg .part L.wk r.wk F.wk (E.wk c)) at hw
  have d (A : Assn (model 𝔸) Γ) (p : Silmaril.SSA.FixIgnores.Precise A) :
      Der (baseSpecs 𝔸) E (.reg .part L (.exhale .unit A.wk r.wk) (A.star F) (E.seq E.exhale c)) :=
    .exhale .unit p (hw.conseq (fun _ _ hx => hx.1))
  have hf : Der (baseSpecs 𝔸) E
      (.reg .part L (.op SEOp.free l r.wk) ((ptAny l).star F) (E.seq (E.act SEOp.free l) c)) := by
    apply Der.op (Sg := baseSpecs 𝔸) (f := SEOp.free) l .unit (F := F)
    change Der _ E (.reg .part L.wk r.wk (Assn.emp.star F.wk) (E.wk c))
    rw [SSA.Std.emp_star]
    exact hw
  have e : ((pt (𝔸 := 𝔸) l v).star F).Entails ((ptAny l).star F) := by
    rintro γ w ⟨x, y, hx, hy, hj⟩
    exact ⟨x, y, ⟨_, hx⟩, hy, hj⟩
  have ha := d _ (any_precise l)
  have hb := d _ (exact_precise l v)
  have eq := derive (.freeExhale l r.wk) hf ha
  exact (eq.conseqEq e).transReg (.exhaleWeaken (P := (pt l v).wk) (P' := (ptAny l).wk)
    (F := F) .unit _ (fun _ _ hx => ⟨_, hx⟩) (any_precise l) (ha.conseq e) hb)

private theorem weaken_exhale (r : RTm (model 𝔸) Γ k .reg) (U : Assn (model 𝔸) Γ) :
    (RTm.exhale .unit U.wk r.wk).wk (A := .unit) = .exhale .unit U.wk.wk r.wk.wk := by
  rw [wk_eq_subst, RTm.subst, subst_wk, Assn.substS_wk, Assn.substS_ofRen, ← Assn.wk_eq_ren, ← wk_eq_subst]

/-- Allocation followed by freeing the result, derived using only
allocation/new and free/exhale. The extra location-context typing
avoids unrestricted weakening through replacement. -/
theorem alloc_free_via_new (g : EffectSubst E) (v : Tm sig .pure Γ (.base .val))
    (h : Der (baseSpecs 𝔸) E (.reg .part L r F a))
    (hw : Der (baseSpecs 𝔸) E (.reg .part (L.wk (A := .base SBase.loc)) r.wk F.wk (E.wk a))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) r F) := by
  let U : Assn (model 𝔸) (.base SBase.loc :: Γ) := pt (.var .z) v.wk
  have post : ((specs 𝔸).sp SEOp.alloc).postAt v .unit = U := by
    ext γ w
    change w = Heap.single γ.2 ((model 𝔸).val v γ.1) ↔ w ∈ (pt (.var .z) v.wk).sat γ
    rw [mem_pt, SSA.Std.val_var_z, Model.val_wk']
  have eq := free_exact g (.var .z) v.wk hw
  change Der _ E (.eqReg _ _ _ (U.star F.wk)) at eq
  rw [← post] at eq
  have e := Der.congOp (Sg := baseSpecs 𝔸) (f := SEOp.alloc) (v := v) (v' := v) (F := F) .unit (fun _ => rfl) eq
  change Der _ E (.eqReg _ _ _ (Assn.emp.star F)) at e
  rw [SSA.Std.emp_star] at e
  have hd : Silmaril.SSA.FixIgnores.Precise (U.wk (A := .unit)) :=
    fun γ => exact_precise (.var .z) v.wk γ.1
  have ht := weaken_nameFree g (weaken_nameFree g hw .unit supp_punit) .unit supp_punit
  have ex : Der (baseSpecs 𝔸) E (.reg .part L.wk.wk (.exhale .unit U.wk.wk r.wk.wk.wk)
      (U.wk.star (F.wk.wk (A := .unit))) (E.seq E.exhale (E.wk (E.wk a)))) :=
    .exhale .unit hd (Der.conseq ht (fun _ _ hx => hx.1))
  have commute {Δ : Ctx sig} (B : sig.Ty) (ε : E.E Δ) :
      E.seq E.exhale (E.wk (A := B) ε) = E.wk (E.seq E.exhale ε) := by
    simp only [← g.of_wk, g.seq, g.exhale]
  rw [commute, commute] at ex
  have inhale := Der.inhale (F := F.wk) (ε := E.wk (E.seq E.exhale a)) ex
  rw [← wk_inhale_seq g] at inhale
  have hn := Der.new (P := F) (inhale.conseq (fun _ _ hx => hx.1))
  have b := hn
  rw [← weaken_exhale r.wk U] at b
  have bridge := apply_rule (E := E) (.allocNew v (.exhale .unit U.wk r.wk.wk))
    (base_sound e).2.1.typ (base_sound b).typ
  rw [weaken_exhale] at bridge
  exact e.transReg (bridge.transReg (.newInhaleExhale r (ResourceLaws.fresh_room v) hd hn h))

/-- A single continuation typing at the read contract suffices. The
substituted branch, observation and original read are all derived. -/
theorem read_from_post (g : EffectSubst E) {t : RTm (model 𝔸) (.base .val :: Γ) k .reg}
    (h : Der (baseSpecs 𝔸) E (.reg .part L.wk t
      ((((specs 𝔸).sp SEOp.read).postAt l v).star F.wk) (E.wk a))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.read l t) (t.subst₁ v) ((pt l v).star F)) := by
  let U : Assn (model 𝔸) (.base SBase.val :: Γ) := pt l.wk (.var .z)
  have eq : U.subst v = pt l v := by
    ext γ w
    change w ∈ (U.fam γ).sat ((model 𝔸).val v γ) ↔ _
    rw [show U.fam γ = ptValF ((model 𝔸).val l γ) from fam_pt_val l γ]
    rfl
  have hd := Der.op (Sg := baseSpecs 𝔸) (f := SEOp.read) (F := F) l v h
  change Der _ E (.reg .part L _ ((pt l v).star F) _) at hd
  have ht : Der (baseSpecs 𝔸) E (.reg .part L.wk t
      (((pt l v).star F).wk.and (Assn.eqTop v)) (E.wk a)) := by
    rw [read_postAt] at h
    refine h.conseq ?_
    rintro γ w ⟨⟨x, y, hx, hy, hj⟩, he⟩
    exact ⟨x, y, ⟨he, hx⟩, hy, hj⟩
  have hc := beta_one (Q := Assn.eqTop v) g v (fun _ _ _ => rfl) ht
  rw [← eq] at ht
  have ho := Der.observe (P := U) (F := F) v (fun γ => by
    rw [show U.fam γ = ptValF ((model 𝔸).val l γ) from fam_pt_val l γ]
    exact ptValF_functional _) ht
  rw [eq] at ho
  exact read_via_observe (fun _ _ ⟨x, y, hx, _, hj⟩ => ⟨x, y, hx, trivial, hj⟩) hd ho hc

/-- The dead store equation at a jump holds up to the stoup which
forgets the contents of the cell. No typing of a body is assumed. -/
theorem dead_store_jump {A : sig.Ty} {U : Assn (model 𝔸) (A :: Γ)} (g : EffectSubst E)
    (l : Tm sig .pure Γ (.base SBase.loc)) (w : Tm sig .pure Γ (.base .val)) (x : Tm sig .pure Γ A) :
    let B := ptAny (𝔸 := 𝔸) l
    let jump := RTm.app (Silmaril.SSA.FixIgnores.entry B.wk) x
    Der (baseSpecs 𝔸) E (.eqReg (Silmaril.SSA.FixIgnores.inv U B.wk)
      (.op SEOp.write (.pair l w) jump.wk) jump ((U.subst x).star B)) := by
  have h := jump_ignores (Sg := baseSpecs 𝔸) (P := U) g (any_precise l) x
  rw [SSA.Std.star_comm] at h
  dsimp only
  rw [SSA.Std.star_comm]
  exact dead_store w g h

end SSA.RuleCorrespondence.Proofs
