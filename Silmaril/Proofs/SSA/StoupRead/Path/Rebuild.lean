module

public import Silmaril.SSA.StoupRead.Path.Defs
import Silmaril.Proofs.SSA.StoupRead.Path.Trace

/-! # Recover a syntactic derivation by exposing the actual cell as an existential ghost -/

public section

namespace Silmaril.SSA.StoupRead.Proofs

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ Δ : Ctx Std.sig} {l : Std.sig.LTy} {A B : Std.sig.Ty}
variable {Ax : CAx (Std.thr 𝔸)} {μ : Mode} {Q : CAssn (Std.thr 𝔸) Γ}
variable {L : LTyR (Std.thr 𝔸).parts Γ l} {n : Nat}

private theorem path_ren {r : CTm (Std.thr 𝔸) Γ (.arr A) .reg}
    (p : Path r n) (ρ : Ren Γ Δ) : Path (r.ren ρ) n := by
  induction p generalizing Δ with
  | jump v => exact .jump (v.ren ρ)
  | read v _ ih => exact .read (v.ren ρ) (ih ρ.lift)

private theorem reaches_wk {r : CTm (Std.thr 𝔸) Γ l .reg} (h : Reaches L r Q) :
    Reaches (L.wk (A := B)) r.wk Q.wk := by
  rintro ⟨γ,b⟩ w hw
  apply (follows_wk r γ b () w _).mpr
  apply follows_mono (join_emp w) (h γ w hw)
  intro x hx
  rwa [LTyR.at_wk]

/-- Retain exactly the possible remainders of Q after peeling off X. -/
private def rest (X Q : CAssn (Std.thr 𝔸) Γ) : CAssn (Std.thr 𝔸) Γ where
  sat γ := {f | ∃ a w, a ∈ X.sat γ ∧ w ∈ Q.sat γ ∧ Join a f w}
  smul_mem π γ f := by
    rintro ⟨a, w, ha, hw, j⟩
    exact ⟨π • a, π • w, X.smul_mem π γ _ ha, Q.smul_mem π γ _ hw, NomSepAlg.join_smul π j⟩

private theorem same_value {l : 𝔸} {x y : Val 𝔸} {f g w : PartOf 𝔸}
    (h : Join (stPart (Std.thr 𝔸) (Heap.single l x)) f w)
    (k : Join (stPart (Std.thr 𝔸) (Heap.single l y)) g w) : x = y :=
  Option.some.inj ((Heap.join_val h.1.1 (Std.single_val_self l x)).symm.trans
    (Heap.join_val k.1.1 (Std.single_val_self l y)))

private theorem continuation {v : Tm Std.sig .pure Γ (.base .loc)}
    {r : CTm (Std.thr 𝔸) (.base .val :: Γ) l .reg}
    (h : Reaches L (.op .read v r) Q) (e : Tm Std.sig .pure Γ (.base .val)) :
    let sp := (Std.specs 𝔸).sp .read
    Reaches L.wk r ((liftA (Std.thr 𝔸) (sp.postAt v e)).star
      (rest (liftA (Std.thr 𝔸) (sp.preAt v e)) Q).wk) := by
  rintro sp ⟨γ,b⟩ w ⟨p, f, ⟨⟨eq, hp⟩, tp, op⟩, ⟨p', w', ⟨hp', tp', op'⟩, hq, j'⟩, j⟩
  let a := stPart (Std.thr 𝔸) (Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val e γ))
  have pa : p = a := Prod.ext (Prod.ext hp tp) op
  have pa' : p' = a := Prod.ext (Prod.ext hp' tp') op'
  rw [pa] at j
  rw [pa'] at j'
  have hw := join_func j' j
  subst w'
  obtain ⟨u, g, k, next⟩ := h γ w hq
  have ub : u = b := (same_value k j).trans eq.symm
  subst u
  apply follows_mono (join_emp w) next
  intro y hy
  rwa [LTyR.at_wk]

theorem rebuild {r : CTm (Std.thr 𝔸) Γ (.arr A) .reg} {Z : CAssn (Std.thr 𝔸) (A :: Γ)}
    {φ ε : Fx} (path : Path r n) (reach : Reaches (.arr A Z φ) r Q) (bound : φ.le ε) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.reg μ (.arr A Z φ) r Q ε) := by
  induction n generalizing Γ with
  | zero =>
    cases path with
    | jump v =>
      refine .conseq (by decide) _ (.app (by decide) _ (.stoup (by decide) _) v bound) ?_
      intro γ w hw
      change w ∈ Z.sat (γ, (Std.thr 𝔸).parts.val v γ)
      rw [(Std.thr 𝔸).val_eq]
      exact reach γ w hw
  | succ n ih =>
    cases path with
    | @read Γ v r n tail =>
      let B : Std.sig.Ty := .base .val
      let M := LTyR.arr A Z φ
      let v' := v.wk (B := B)
      let r' := r.ren (Ren.wk (A := B)).lift
      let e : Tm Std.sig .pure (B :: Γ) B := .var .z
      let sp := (Std.specs 𝔸).sp Std.SEOp.read
      let X := liftA (Std.thr 𝔸) (sp.preAt v' e)
      let F := rest X Q.wk
      have pre : Q.Entails (X.star F).ex := by
        intro γ w hw
        obtain ⟨b, f, j, _⟩ := reach γ w hw
        let a := stPart (Std.thr 𝔸) (Heap.single ((Std.model 𝔸).val v γ) b)
        have ha : a ∈ X.sat (γ,b) := by
          refine ⟨?_, rfl, rfl⟩
          change Heap.single _ b = Heap.single ((Std.model 𝔸).val v' (γ,b)) ((Std.model 𝔸).val e (γ,b))
          simp only [v', Tm.wk, Model.val_ren, e, Model.val, Model.var]
          rw [Model.renEnv_wk]
        exact ⟨b, a, f, ha, ⟨a, w, ha, hw, j⟩, j⟩
      have step : Reaches M.wk (.op .read v' r') Q.wk := reaches_wk reach
      have next := continuation step e
      have child : CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv)
          (.reg μ M.wk.wk r' ((liftA (Std.thr 𝔸) (sp.postAt v' e)).star F.wk) ε) :=
        ih (path_ren tail _) next
      have read : CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv)
          (.reg μ M.wk (.op .read v' r') (X.star F) (Fx.one.both ε)) :=
        .op (rules := (· ≠ .roInv)) (𝓔 := Std.eff 𝔸) (Sg := Std.specs 𝔸)
          (by decide) μ (f := Std.SEOp.read) (ε := ε) v' e child
      refine .conseq (by decide) μ (.exReg (by decide) μ (A := B) ?_) pre
      exact .subEffectReg (by decide) μ read (Fx.le_both (Fx.one_le _) (Fx.le_refl _))

section

variable {m : Nat} {φ ε : Fx} {b : Bool}
variable {Z : CAssn (Std.thr 𝔸) (A :: Γ)} {H : CAssn (Std.thr 𝔸) (B :: Γ)}
variable {u v : CTm (Std.thr 𝔸) (B :: Γ) (.arr A) .reg}
variable {t t' : CTm (Std.thr 𝔸) Γ l (.lab (.arr A))}

/-- Label equations depend only on the two assertion domains. Reconstruct
both bodies at the exit effect, substitute there, then restore the annotation. -/
theorem subst_eq_label (laws : CLaw.SubstClosed (Std.eff 𝔸) Ax) (pu : Path u n) (pv : Path v m)
    (dt : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t (.arr A Z φ)))
    (dt' : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t' (.arr A Z φ)))
    (et : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b L t t' (.arr A Z φ)))
    (eu : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b (.arr A Z φ) (.lam u) (.lam v) (.arr B H ε))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax
      (.eqLab b L ((CTm.lam u).ssubst t) ((CTm.lam v).ssubst t') (.arr B H ε)) := by
  let K := LTyR.arr B H φ
  let M := LTyR.arr A Z φ
  obtain ⟨hu, hv⟩ := reaches_eq_lam eu
  have du : CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.lab .part M (.lam u) K) :=
    .lam (by decide) _ (rebuild pu hu (Fx.le_refl φ))
  have dv : CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.lab .part M (.lam v) K) :=
    .lam (by decide) _ (rebuild pv hv (Fx.le_refl φ))
  have e : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b M (.lam u) (.lam v) K) :=
    .effLab eu rfl rfl
  exact .effLab (CDerOn.ssubst_eqLab_of_noRoInv laws (fun _ h => h) dt dt' du dv et e) rfl rfl

end

open RefinedConcurrent

theorem read_twice (laws : CLaw.SubstClosed (Std.eff 𝔸) Ax)
    (v : Tm Std.sig .pure Γ (.base .loc)) :
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let M := LTyR.arr (I := (Std.thr 𝔸).parts) .unit Q.wk Fx.one
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg .tot M (r.ssubst t) Q Fx.one) := by
  intro r t Q M
  have path : Path r 1 := .read v (.jump .unit)
  have reach : Reaches M r Q := by
    intro γ w hw
    have eq : w = stPart (Std.thr 𝔸)
        (Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val (Std.numT 0) γ)) :=
      Prod.ext (Prod.ext hw.1 hw.2.1) hw.2.2
    subst w
    exact ⟨_, emp, join_emp _, hw⟩
  have hr := rebuild (μ := .tot) (Ax := Ax) path reach (Fx.le_refl _)
  have ht : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .tot M t M) :=
    .lam .tot (CDer.wk_reg laws hr.toCDer .unit)
  exact hr.ssubst_reg_of_noRoInv laws (fun _ h => h) id ht

end Silmaril.SSA.StoupRead.Proofs
