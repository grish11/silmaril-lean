module

public import Silmaril.SSA.HavocDerivations.Response.Thms

/-! # Exchange and absorption for an independent write of the current value -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.unit :: Γ) k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private theorem sub : (pt (𝔸 := 𝔸) l w).Entails ((spec SEOp.write).preAt (.pair l w) .unit) := by
  rw [write_preAt]
  exact fun _ _ h => ⟨_, h⟩

private theorem post :
    (spec SEOp.write).postAt (.pair l w) .unit = (pt (𝔸 := 𝔸) l w).wk := by
  rw [write_postAt]

private theorem weaken :
    (input Q (pt l w) F).Entails (input Q ((spec SEOp.write).preAt (.pair l w) .unit) F) := by
  rintro γ _ ⟨a, u, ha, ⟨d, t, ⟨hp, ht, ho⟩, hf, j⟩, j'⟩
  exact ⟨a, u, ha, ⟨d, t, ⟨sub γ hp, ht, ho⟩, hf, j⟩, j'⟩

private theorem write {s : CTm T Γ k .reg}
    (h : D (.reg .part L s (input Q (pt l w) F) ε)) :
    D (.eqReg b L (.op SEOp.write (.pair l w) s.wk) s (input Q (pt l w) F)) := by
  have hs := h.wk_reg closed .unit
  change D (.reg .part L.wk s.wk (input Q.wk (pt l w).wk F.wk) ε) at hs
  rw [← post, input_swap] at hs
  have o := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F)
    (ε := ε) .part (f := SEOp.write) (.pair l w) .unit hs
  have a : (input Q (pt l w) F).Entails ((liftA T (pt l w)).star .top) := by
    rw [input_swap]
    exact fun _ _ ⟨x, y, hx, _, j⟩ => ⟨x, y, hx, trivial, j⟩
  rw [star_left_comm] at o
  exact .law' (.ax (.writeSame l w s a)) (.conseq .part o weaken) h

private theorem wk_reset (s : CTm T Γ k .reg) :
    (CTm.havoc Q s).wk (A := .unit) = CTm.havoc Q.wk s.wk := by
  rw [CTm.wk_eq_subst, CTm.subst_havoc, Assn.substS_ofRen, ← Assn.wk_eq_ren, ← CTm.wk_eq_subst]

private theorem written (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    {s : CTm T Γ k .reg} (h : D (.reg .part L s (input Q (pt l w) F) ε)) :
    D (.eqReg b L (p.region Q SEOp.write (.pair l w) s.wk) (CTm.havoc Q s)
      (input Q (pt l w) F)) := by
  have e := write (b := b) (l := l) (w := w) (F := F) (Q := Q) (UpTo.typing closed hd h)
  rw [wk_reset] at e
  cases p
  · exact UpTo.congruence closed hd (write h)
  · exact e
  · exact (UpTo.congruence closed hd e).transReg (UpTo.idem closed hd h)

/-- A write to a cell already holding the given value satisfies both
§4.8 equations for arbitrary precise Q. The suffix need not ignore the
response variable. Take p to be before or both. -/
theorem write_same (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.write).postAt (.pair l w) .unit) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.write (.pair l w) r)
      (.op SEOp.write (.pair l w) (CTm.havoc Q.wk r)) (input Q (pt l w) F)) := by
  let K := resultType Q SEOp.write (.pair l w) .unit
  let u : CTm T Γ (.arr .unit) .reg := .app .stoup .unit
  have ku : K = .arr .unit (liftA T (Q.star (pt l w))).wk Fx.none := by
    unfold K resultType
    rw [post]
    rfl
  have uty : D (.reg .part K u (input Q (pt l w) .emp) Fx.none) := by
    rw [ku, input_eq, star_emp]
    exact SSA.Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ _ x => x)
  have ret : D (.reg .part K.wk (response .unit) (input Q (pt l w) .emp).wk Fx.none) := by
    rw [ku, input_eq, star_emp]
    exact SSA.Std.CDer.exit .part (.var .z) (Fx.le_refl _) (fun _ _ x => x)
  have unit : D (.eqReg b K.wk (response .unit) u.wk
      (input Q.wk ((spec SEOp.write).postAt (.pair l w) .unit) .emp)) := by
    rw [post]
    have z : (response (𝔸 := 𝔸) (Γ := .unit :: Γ) .unit).subst₁ (.var .z) = response .unit := by
      simp [response, CTm.subst₁, CTm.subst, Tm.subst, Subst.cons]
    have x : (response (𝔸 := 𝔸) (Γ := .unit :: Γ) .unit).subst₁ .unit = u.wk := by
      simp [response, CTm.subst₁, CTm.subst, Tm.subst, Subst.cons, u, CTm.wk, CTm.ren, Tm.ren]
    rw [← z, ← x]
    apply CDer.rewrite (ε := Fx.none) (ε' := Fx.none) (L := K.wk) (Sg := specs 𝔸) (𝓔 := eff 𝔸)
      (response (Γ := .unit :: Γ) .unit) (v := .var .z) (w := .unit)
    · exact fun _ _ => rfl
    · rwa [z]
    · rw [x]
      exact uty.wk_reg closed .unit
  have reduce (i : Placement) : D (.eqReg b K (i.region Q SEOp.write (.pair l w) (response .unit))
      (CTm.havoc Q u) (input Q (pt l w) .emp)) := by
    have g := placement_congr (F := .emp) (f := SEOp.write) (v := .pair l w) (e := .unit) i hd unit
    exact (g.eqConseq weaken).transReg (written i hd uty)
  have test := (reduce p).transReg (reduce .after).symmReg
  rw [input_eq, star_emp] at test
  exact of_response (f := SEOp.write) (v := .pair l w) (e := .unit) (t := .after) hd sub test h

end SSA.HavocDerivations.Proofs
