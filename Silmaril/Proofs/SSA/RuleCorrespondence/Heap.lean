module

public import Silmaril.SSA.RuleCorrespondence.HeapRules
public import Silmaril.SSA.ResourceLaws.Write.Thms
public import Silmaril.SSA.RuleCorrespondence.Prefix

/-!
# Validity of the sequential heap schemas

New specialization of Neel Krishnaswami's *ssa-v2*, `Ref.Der.sound`.
The shared prefix decompositions adapt his `Std.agreeAt_ax` to the base
syntax. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {L : LTyR (model 𝔸) Γ k} {r s : RTm (model 𝔸) Γ k .reg} {P : Assn (model 𝔸) Γ}

private abbrev allowed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  Machine.TStep 𝔸 (asig 𝔸) (TyDen (model 𝔸).base) (Heap 𝔸)

private theorem acts (f : SEOp) (x : (model 𝔸).ty (sig.esrc f)) :
    Machine.Acts (allowed 𝔸) ((model 𝔸).act f x) :=
  Machine.Acts.op trivial

private theorem havocActs (l : 𝔸) :
    Machine.Acts (allowed 𝔸) ((model 𝔸).havocT (ptAnyF l)) :=
  Machine.Acts.bind (Machine.Acts.op (ptAnyF_determinate l)) fun _ => Machine.Acts.op trivial

private theorem known {l : Tm sig .pure Γ (.base .loc)} {v : Tm sig .pure Γ (.base .val)}
    {γ : (model 𝔸).env Γ} {w g h : Heap 𝔸} (hpre : h ∈ ((pt l v).star .top).sat γ)
    (hj : Join h g w) : w.val ((model 𝔸).val l γ) = some ((model 𝔸).val v γ) := by
  obtain ⟨p, _, hp, _, hi⟩ := hpre
  obtain rfl : p = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val v γ) := hp
  exact Heap.join_val hj (Heap.join_val hi (single_val_self _ _))

private theorem compare {X : Type} [Nominal 𝔸 X] {γ : (model 𝔸).env Γ} {w : Heap 𝔸}
    {c d : (model 𝔸).T X} {κ : X → (model 𝔸).T ((model 𝔸).lab k)} {D : Finset 𝔸}
    (hn : ¬ (model 𝔸).M.Faults (r.den γ) w) (hm : ¬ (model 𝔸).M.Faults (s.den γ) w)
    (hc : Supports (↑D : Set 𝔸) c) (hd : Supports (↑D : Set 𝔸) d)
    (hk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) κ)
    (ha : Machine.Acts (allowed 𝔸) c) (hb : Machine.Acts (allowed 𝔸) d)
    (he : (model 𝔸).Mt.AgreeNom D c d w)
    (hl : r.den γ = Tree.bind c κ) (hr : s.den γ = Tree.bind d κ) :
    (model 𝔸).M.out (r.den γ) w = (model 𝔸).M.out (s.den γ) w := by
  rw [hl] at hn ⊢
  rw [hr] at hm ⊢
  exact bind_agreeNom equivariant noInvent Heap.w1 ha hb hc hd hk hn hm he

private theorem const_support (r : RTm (model 𝔸) Γ k .reg) (γ : (model 𝔸).env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (fun _ : PUnit => r.den γ) :=
  fun π hπ _ => r.supports_den γ π hπ

private theorem write_enabled {γ : (model 𝔸).env Γ} {w : Heap 𝔸} {l : Tm sig .pure Γ (.base .loc)}
    {v : Tm sig .pure Γ (.base .val)} {t : RTm (model 𝔸) (.unit :: Γ) k .reg}
    (h : ¬ (model 𝔸).M.Faults ((RTm.op SEOp.write (.pair l v) t).den γ) w) :
    (model 𝔸).val l γ ∈ w.dom := by
  rw [RTm.den, val_pair] at h
  have h0 := Machine.not_faults_of_bind (Machine.withGhost_equivariant equivariant)
    ((RTm.lam t).funSupports_den γ) h
  exact SSA.Std.write_ne_none (𝔸 := 𝔸) (v := (model 𝔸).val v γ) (fun e => h0 (Machine.faults_op_iff.mpr e))

private theorem denote_write (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (t : RTm (model 𝔸) Γ k .reg) (γ : (model 𝔸).env Γ) :
    (RTm.op SEOp.write (.pair l v) t.wk).den γ =
      Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val v γ)) fun _ => t.den γ := by
  rw [RTm.den, val_pair]
  congr 1
  funext x
  rw [RTm.den_wk]

/-- The conclusions include both framed triples. Equations compare all
nominal returns and possible divergence in each fixed frame. -/
theorem heap_valid (he : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    EqReg L r s P := by
  refine ⟨validReg_none_iff.mpr hr, validReg_none_iff.mpr hs, ?_⟩
  intro γ h hh g w hj
  have hn := (hr γ h hh g w hj).1
  have hm := (hs γ h hh g w hj).1
  let D := supp (𝔸 := 𝔸) γ ∪ supp (𝔸 := 𝔸) w
  have hD : supp (𝔸 := 𝔸) γ ⊆ D := Finset.subset_union_left
  have hw : supp (𝔸 := 𝔸) w ⊆ D := Finset.subset_union_right
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := by simp [supp_punit]
  cases he with
  | read l v t hp =>
    refine compare hn hm (supports_actD SEOp.read l γ hD)
      (Machine.supports_ret_of_supp ((supp_val v γ).trans hD))
      ((RTm.lam t).funSupports_den γ) (acts _ _) (.ret _ _)
      (agreeNom_read (known (hp γ hh) hj) D) rfl ?_
    rw [RTm.den_subst₁, Tree.ret_bind]
    rfl
  | writeSame l v _ hp =>
    refine compare hn hm (supports_writeD l v γ hD) (Machine.supports_ret_of_supp hu)
      (const_support s γ) (acts _ _) (.ret _ _) (agreeNom_write_same (known (hp γ hh) hj) D) ?_ ?_
    · exact denote_write _ _ _ _
    · rw [Tree.ret_bind]
  | writeWrite l v u t =>
    have s₁ := supports_writeD l v γ hD
    have s₂ := supports_writeD l u γ hD
    refine compare hn hm (supports_bind' s₁ (fun π hp _ => s₂ π hp)) s₂ (const_support t γ)
      ((acts _ _).bind fun _ => acts _ _) (acts _ _)
      (agreeNom_write_write (write_enabled hn) hw ((supp_val u γ).trans hD)) ?_ ?_
    · rw [Tree.bind_assoc, RTm.den, val_pair]
      congr 1
      funext x
      rw [RTm.den, val_pair, val_wk', val_wk']
      congr 1
      funext y
      rw [RTm.den_wk, RTm.den_wk]
    · exact denote_write _ _ _ _
  | writeFree l v t =>
    have s₁ := supports_writeD l v γ hD
    have s₂ := supports_actD SEOp.free l γ hD
    refine compare hn hm (supports_bind' s₁ (fun π hp _ => s₂ π hp)) s₂ (const_support t γ)
      ((acts _ _).bind fun _ => acts _ _) (acts _ _)
      (agreeNom_write_free (mem_of_val l γ hD) ((supp_val v γ).trans hD) hw) ?_ ?_
    · rw [Tree.bind_assoc, RTm.den, val_pair]
      congr 1
      funext x
      rw [RTm.den, val_wk']
      congr 1
      funext y
      rw [RTm.den_wk, RTm.den_wk]
    · rw [RTm.den]
      congr 1
      funext x
      rw [RTm.den_wk]
  | allocFree v _ =>
    refine compare hn hm (supports_bind' (supports_actD SEOp.alloc v γ hD)
      (fun π _ x => (model 𝔸).smul_act π SEOp.free x)) (Machine.supports_ret_of_supp hu)
      (const_support s γ) ((acts _ _).bind fun _ => acts _ _) (.ret _ _)
      (agreeNom_alloc_free hw) ?_ ?_
    · rw [Tree.bind_assoc, RTm.den]
      congr 1
      funext x
      rw [RTm.den, Ref.val_var_z]
      congr 1
      funext y
      rw [RTm.den_wk, RTm.den_wk]
    · rw [Tree.ret_bind]
  | freeExhale l t =>
    exact compare hn hm (supports_actD SEOp.free l γ hD)
      ((supports_exhale (ptAny l).wk γ).mono (Finset.coe_subset.2 hD))
      ((RTm.lam t).funSupports_den γ) (acts _ _) (.op (ptAnyF_determinate ((model 𝔸).val l γ)))
      (agreeNom_free_exhale _ D w) rfl rfl
  | readObserve l t =>
    have hq := (supports_observe (pt (𝔸 := 𝔸) (l.wk (B := (.base SBase.val : sig.Ty)))
      (.var .z)) γ).mono (Finset.coe_subset.2 hD)
    rw [fam_pt_val] at hq
    refine compare (κ := fun x => t.den (γ, x)) hn hm (supports_actD SEOp.read l γ hD) hq
      ((RTm.lam t).funSupports_den γ) (acts _ _) (.op (ptValF_functional _))
      (agreeNom_read_observe _ D w) rfl ?_
    rw [RTm.den, fam_pt_val]
  | writeHavoc l v t =>
    have sh := supports_havocD l γ hD
    refine compare hn hm (supports_bind' (supports_writeD l v γ hD) (fun π hp _ => sh π hp))
      sh (const_support t γ) ((acts _ _).bind fun _ => havocActs _) (havocActs _)
      (agreeNom_write_havoc (mem_of_val l γ hD) ((supp_val v γ).trans hD) hw)
      ?_ (RTm.den_havoc _ t γ)
    rw [Tree.bind_assoc, RTm.den, val_pair]
    congr 1
    funext x
    rw [RTm.den_havoc, fam_ptAny_wk', RTm.den_wk]
  | havocFree l t =>
    have sf := supports_actD SEOp.free l γ hD
    refine compare hn hm (supports_bind' (supports_havocD l γ hD) (fun π hp _ => sf π hp))
      sf (const_support t γ) ((havocActs _).bind fun _ => acts _ _) (acts _ _)
      (agreeNom_havoc_free (mem_of_val l γ hD) hw) ?_ ?_
    · rw [RTm.den_havoc, RTm.den, Tree.bind_assoc]
      congr 1
      funext x
      congr 1
      funext y
      rw [RTm.den_wk]
    · rw [RTm.den]
      congr 1
      funext x
      rw [RTm.den_wk]
  | allocNew v t =>
    have hv := (supp_val (I := model 𝔸) v γ).trans hD
    refine compare (κ := fun x => t.den (γ, x)) (d := Tree.bind (model 𝔸).new fun x =>
      Tree.bind ((model 𝔸).inhale .unit (ptF x ((model 𝔸).val v γ))) fun _ => Tree.ret x)
      hn hm (supports_actD SEOp.alloc v γ hD)
      (supports_bind' (supports_new D) ?_) ((RTm.lam t).funSupports_den γ)
      (acts _ _) ((Machine.Acts.op trivial).bind fun _ =>
        (Machine.Acts.op trivial).bind fun _ => .ret _ _) (agreeNom_alloc_new hv hw) rfl ?_
    · intro π hπ x
      rw [Tree.smul_bind, Model.smul_inhale, smul_ptF,
        smul_eq_of_fixes_supp fun a ha => hπ a (hv ha)]
      congr 1
      funext y
      exact Tree.smul_ret π x
    · rw [RTm.den, Tree.bind_assoc]
      congr 1
      funext x
      rw [RTm.den, fam_pt_new, Tree.bind_assoc]
      congr 1
      funext y
      rw [RTm.den_wk, Tree.ret_bind]
  | allocWrite v u t =>
    have hv := (supp_val (I := model 𝔸) v γ).trans hD
    have hu' := (supp_val (I := model 𝔸) u γ).trans hD
    refine compare (κ := fun x => t.den (γ, x)) hn hm (supports_bind' (supports_actD SEOp.alloc v γ hD) ?_)
      (supports_actD SEOp.alloc u γ hD) ((RTm.lam t).funSupports_den γ)
      ((acts _ _).bind fun _ => (acts _ _).bind fun _ => .ret _ _) (acts _ _)
      (agreeNom_alloc_write hv hu' hw) ?_ rfl
    · intro π hπ x
      rw [Tree.smul_bind, Model.smul_act]
      congr 1
      · change (model 𝔸).act SEOp.write (π • x, π • (model 𝔸).val u γ) = _
        rw [smul_eq_of_fixes_supp fun a ha => hπ a (hu' ha)]
      · funext y
        exact Tree.smul_ret π x
    · rw [RTm.den, Tree.bind_assoc]
      congr 1
      funext x
      rw [RTm.den, val_pair, val_wk', Ref.val_var_z, Tree.bind_assoc]
      congr 1
      funext y
      rw [RTm.den_wk, Tree.ret_bind]
  | writeRefill l v t =>
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((w.hdom _).mp (write_enabled hn))
    have eq := ResourceLaws.write_refill l v γ (t.supports_den γ) _ ⟨b, rfl⟩ _ _ (join_comm (join_erase_single hb))
    rw [denote_write, eq]
    congr 1
    rw [RTm.den]
    congr 1
    funext x
    rw [RTm.den]
    congr 1
    funext y
    rw [RTm.den_wk, RTm.den_wk]
  | havocWrite l v t =>
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((w.hdom _).mp (write_enabled hm))
    rw [RTm.den_havoc, denote_write]
    exact ResourceLaws.havoc_write l v γ (t.supports_den γ) _ ⟨b, rfl⟩ _ _ (join_comm (join_erase_single hb))
  | commute f f' v u e e' t hp =>
    obtain ⟨hab, h₀, ⟨a, b, ha, hb, jab⟩, _, j₀⟩ := hp γ hh
    obtain ⟨_, _, j⟩ := join_assoc j₀ hj
    have enabled : ∀ (f : SEOp) (x : (model 𝔸).ty (sig.esrc f))
        (y : (model 𝔸).ty ((specs 𝔸).sp f).G) (a : Heap 𝔸),
        a ∈ ((specs 𝔸).sp f).pre x y → (mach 𝔸).step ⟨f, x⟩ a ≠ none := by
      intro f x y a h heq
      obtain ⟨O, eq, _⟩ := specs_valid f x y a h emp a (join_emp a)
      exact Option.some_ne_none O (eq.symm.trans heq)
    have sc := supports_actD f v γ hD
    have sd := supports_actD f' u γ hD
    refine compare hn hm (supports_two sc sd) (supports_two' sc sd)
      (funSupports_cont₂ t γ id id (fun _ _ => rfl) (fun _ _ => rfl))
      ((acts _ _).bind fun _ => (acts _ _).bind fun _ => .ret _ _)
      ((acts _ _).bind fun _ => (acts _ _).bind fun _ => .ret _ _) ?_ ?_ ?_
    · refine agreeNom_commute ⟨f, (model 𝔸).val v γ⟩ ⟨f', (model 𝔸).val u γ⟩
        (f := Prod.mk) (fun _ _ _ => rfl) ?_ ?_ hw (enabled f _ _ a ha) (enabled f' _ _ b hb) jab j
      · rw [ActSig.supp_act]
        exact (supp_val (I := model 𝔸) v γ).trans hD
      · rw [ActSig.supp_act]
        exact (supp_val (I := model 𝔸) u γ).trans hD
    · rw [RTm.den, Tree.bind_assoc]
      congr 1
      funext x
      rw [RTm.den, val_wk', Tree.bind_assoc]
      simp only [Tree.ret_bind, id_eq]
    · rw [RTm.den, Tree.bind_assoc]
      congr 1
      funext y
      rw [RTm.den, val_wk', Tree.bind_assoc]
      congr 1
      funext x
      rw [Tree.ret_bind, RTm.den_ren, Model.renEnv_swap]
      rfl

/-- Every derivation using the sequential heap schemas is valid, in both modes,
with no restrictions on the structural rules or equation-based effects. -/
theorem base_sound {E : EffAlg (model 𝔸)} {j : Judg (model 𝔸) E}
    (h : Der (baseSpecs 𝔸) E j) : j.Valid := by
  exact Der.sound (Sg := baseSpecs 𝔸) equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid
    (fun _ _ _ _ h => heap_valid h.1 h.2.1 h.2.2) h

end SSA.RuleCorrespondence.Proofs
