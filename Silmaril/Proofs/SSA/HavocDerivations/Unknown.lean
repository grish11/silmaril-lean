module

public import Silmaril.SSA.HavocDerivations.Read.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms

/-! # Opening an existential witness for the value of an independent cell -/

public section

namespace SSA.HavocDerivations.Proofs

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {r : CTm (thr 𝔸) (.base .val :: Γ) k .reg} {ε : Fx}

local notation "V" => Ty.base SBase.val

private theorem weaken (p : Placement) :
    (p.region Q SEOp.read l r).wk (A := V) =
      p.region Q.wk SEOp.read l.wk (r.ren Ren.wk.lift) := by
  rw [CTm.wk_eq_subst]
  cases p <;>
    simp only [Placement.region, CTm.subst_havoc, CTm.subst, Assn.substS_wk] <;>
    simp only [Assn.substS_ofRen, ← Assn.wk_eq_ren, Tm.subst_ofRen, Subst.lift_ofRen, CTm.subst_ofRen]

private theorem known (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    {w : Tm sig .pure Γ V}
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.read l r) (Placement.after.region Q SEOp.read l r)
      (input Q (pt l w) F)) := by
  cases p
  · exact read_commute hd h
  · rw [← read_preAt]
    exact .reflReg (typed .after hd h)
  · exact read_past hd h

private theorem open_cell :
    (input Q (ptAny l) F).Entails (input Q.wk (pt l.wk (.var .z)) (F.wk (A := V))).ex := by
  rintro γ _ ⟨a, t, ha, ⟨c, g, ⟨⟨w, hw⟩, ht, ho⟩, hg, j⟩, j'⟩
  refine ⟨w, a, t, ha, ⟨c, g, ⟨?_, ht, ho⟩, hg, j⟩, j'⟩
  rw [mem_pt, Model.val_wk', Std.val_var_z]
  exact hw

private theorem insert_witness
    (h : D (.reg .part L.wk r (input Q.wk (pt l.wk (.var .z)) F.wk) ε)) :
    D (.reg .part L.wk.wk (r.ren (Ren.wk (A := V)).lift)
      (input Q.wk.wk ((spec SEOp.read).postAt l.wk (.var .z)) F.wk.wk) ε) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := V))
  have hs := h.subst (CLaw.substClosed ax_substClosed) (σ.lift (A := V))
  change D (.reg .part (L.wk.substS σ.lift) (r.subst σ.lift)
    ((input Q.wk (pt l.wk (.var .z)) F.wk).substS σ.lift) ε) at hs
  rw [LTyR.substS_wk, show L.substS σ = L.wk by rw [LTyR.substS_ofRen, ← LTyR.wk_eq_ren],
    show r.subst σ.lift = r.ren Ren.wk.lift by rw [Subst.lift_ofRen, CTm.subst_ofRen]] at hs
  apply CDer.conseq .part hs
  rintro ⟨⟨γ, w⟩, z⟩ p ⟨a, t, ha, ⟨c, g, ⟨⟨heq, hc⟩, ht, ho⟩, hg, j⟩, j'⟩
  change p ∈ (input Q.wk (pt l.wk (.var .z)) F.wk).sat ((thr 𝔸).parts.substEnv σ.lift ((γ, w), z))
  rw [Model.substEnv_lift, show (thr 𝔸).parts.substEnv σ (γ, w) = γ from (thr 𝔸).parts.substEnv_wk γ w]
  refine ⟨a, t, ha, ⟨c, g, ⟨?_, ht, ho⟩, hg, j⟩, j'⟩
  rw [mem_pt, Model.val_wk', Std.val_var_z]
  rw [Model.val_wk', ← heq] at hc
  exact hc

/-- Both §4.8 laws for an independent read of unknown contents. The
suffix may rely on the cell holding exactly the value just returned. -/
theorem read_any (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk (pt l.wk (.var .z)) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.read l r) (.op SEOp.read l (CTm.havoc Q.wk r))
      (input Q (ptAny l) F)) := by
  have e := known (b := b) (Q := Q.wk (A := V)) p (fun γ => hd γ.1) (insert_witness h)
  rw [← weaken, ← weaken] at e
  exact (CDer.eqEx e).eqConseq open_cell

end SSA.HavocDerivations.Proofs
