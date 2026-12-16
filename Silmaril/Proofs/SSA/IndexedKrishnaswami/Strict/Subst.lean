module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Subst

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict

open _root_.SSA SSA.Indexed SSA.Indexed.NormalTree

variable {S : Sig} {d : Dialect} {Γ Ξ L : Ctx S}

theorem pattern_subst {Γ Ξ : Ctx S} (σ : AtomSubst d Γ Ξ) :
    ∀ {n} (X : Fin n → S.Ty) (v : Tm S .pure Γ (Indexed.product.fold X))
      (t : Rgn S (SSA.Ord.ext Γ (bindings X)) L),
      (pattern X v t).subst σ.toSubst =
        pattern X (v.subst σ.toSubst) (t.subst (σ.extend (bindings X)).toSubst)
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ => by
      simp only [pattern, Rgn.subst, bindings, AtomSubst.extend]
      rw [← σ.lift_toSubst]
      first | rfl | rw [← σ.lift.lift_toSubst]; rfl
  | _ + 3, X, v, t => by
      simp only [pattern, bindings, AtomSubst.extend, Rgn.subst]
      have h := pattern_subst (σ.lift (A := X 0)).lift (fun i => X i.succ) (.var .z) t
      rw [AtomSubst.lift_toSubst, AtomSubst.lift_toSubst] at h
      simp only [Tm.subst, Subst.lift, Tm.up_pure] at h
      exact congrArg (Rgn.letpair (v.subst σ.toSubst)) h

theorem anf_subst (σ : AtomSubst d Γ Ξ) (t : AnfTree d S Γ L) :
    (t.subst σ).rgn = t.rgn.subst σ.toSubst := by
  induction t generalizing Ξ with
  | unpack f X v t ih =>
    rw [AnfTree.subst, AnfTree.unpack_rgn, AnfTree.unpack_rgn, pattern_subst, Atom.subst_tm, ih]
  | cases f X v k ih =>
    rw [AnfTree.subst, AnfTree.cases_rgn, AnfTree.cases_rgn, Lex.cases_subst, Atom.subst_tm]
    simp only [ih, AtomSubst.lift_toSubst]
  | br | let_ | pop | eop | abort | wh =>
    simp only [AnfTree.rgn] at *
    simp only [AnfTree.subst, AnfTree.expand, SSA.Ord.ARgn.rgn, Rgn.subst, Tm.subst,
      Atom.subst_tm, AtomSubst.lift_toSubst, Tm.up_subst, *]

theorem strict_subst (σ : AtomSubst d Γ Ξ) (t : StrictTree d S Γ L) :
    (t.subst σ).rgn = t.rgn.subst σ.toSubst := by
  induction t generalizing Ξ with
  | unpack f X v t ih =>
    rw [StrictTree.subst, StrictTree.unpack_rgn, StrictTree.unpack_rgn, pattern_subst, Atom.subst_tm, ih]
  | tmr | let_ | pop | eop =>
    simp only [StrictTree.rgn] at *
    simp only [StrictTree.subst, StrictTree.expand, SSA.Ord.SRgn.rgn, Rgn.subst, Tm.subst,
      Exit.subst_rgn, Atom.subst_tm, AtomSubst.lift_toSubst, Tm.up_subst, *]

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict
